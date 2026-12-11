# Lean EVM Lang

A typed language for independently executable EVM message programs. The
[structured language reference](LANG.md) describes the current format,
including bindings, loops, byte builders, field layouts, explicit EVM effects
and hidden resource attributes. Parsing and running require neither a HIR nor
the decompiler. A separate Lean proof in the base repository establishes
equivalence to a given source. This repository does not recover programs from
bytecode.

## Try the structured language

Build and test with the pinned Lean toolchain. The checked file uses LF
between lines and ends immediately after the last expression.

```sh
lake build
lake test
printf '%s' 'evm-lang/3 osaka message
@gas(3, 2, memory(30, 0, 32, 6), 2, 3, 3, 2, 0) return evm.keccak256(bytes.zeros(32))' > hash.evm
lake env lean --run LangMain.lean check < hash.evm
lake env lean --run LangMain.lean show < hash.evm
lake env lean --run LangMain.lean run 54 < hash.evm
lake env lean --run LangMain.lean run 53 < hash.evm
```

The reading shows `return evm.keccak256(bytes.zeros(32))`. The ordinary
54-gas run returns 32 bytes, while 53 gas fails before the return. The
standalone command accepts optional calldata as an unprefixed lowercase
hex string after the gas amount. It uses a demonstration world with no
accounts, a mutable frame at address 90 and the pinned environment defaults.
Supply an explicit `High.Input` to use a different world.

The command limits the demonstration to 30 million entry gas, 128 KiB of
calldata, 100,000 machine transitions and a 4 MiB pure byte demand budget.
These are tool limits. The formal machine has no global gas bound.
`Document.preview_exact` connects a successful preview to the reference
runner. Use host resource isolation for untrusted files. The optional pure
budget does not bound the cost of arbitrary nested EVM programs.

## Earlier formats

Version 1 describes a single Osaka message frame with ordered gas checkpoints, a normal stop, or a return/revert of immutable bytes. This package depends on the pinned EVM model for the public entry/precompile configuration. It has no decompiler or HIR dependency.

```text
evm-lang/1 osaka message
charge 2
charge 2
stop gas 0
```

Each line checks the remaining gas before continuing. With 3 gas this example fails at the second charge. With 10 it stops with 6 remaining. An active precompile at the supplied code address takes protocol precedence at entry. The high interpreter receives the message configuration, calldata and entry gas.

`return gas 0 0x01` returns one byte. The bytes grammar also supports `pad_slice 0x1234 1 3` for the three immutable bytes `340000`. Costs and slice bounds are decimal naturals. Canonical text has one ASCII space between words, lowercase hexadecimal bytes and no trailing newline. Every accepted string is a complete canonical document. `EvmLang.parse_pretty` and `EvmLang.pretty_of_parse` prove the two directions. The located printer returns half-open UTF-8 offsets for statement, resource and value occurrences.

Run `lake build` using the checked-in toolchain and lockfile. The [base repository](https://github.com/evm-abstract-lab/lean-evm-decompiler-base) checks whether a given source implements a document. The [decompiler](https://github.com/evm-abstract-lab/lean-evm-decompiler) owns recovery and artifact delivery.

## Closed value expressions

The `evm-lang/2 osaka pure` document adds lexical bindings, tuple destructuring,
a selective `if`, short-circuit `&&` and `||`, explicit EVM integer operations,
and immutable byte expressions. It has its own parser. Version 1 documents,
interpreter and round-trip proofs keep their original meaning.

For example, this expression ignores the middle field and returns the low
32 bits as four big-endian bytes.

```text
evm-lang/2 osaka pure
charge 3
return gas 0 let (x0, _, x1) = unpack_bits<uint112, uint112, uint32>(42); pack_bytes<uint32>(x1)
```

Build the library, then normalize the complete document with the interpreter.

```sh
lake build
printf '%s' 'evm-lang/2 osaka pure
charge 3
return gas 0 let (x0, _, x1) = unpack_bits<uint112, uint112, uint32>(42); pack_bytes<uint32>(x1)' | lake env lean --run examples/Normalize.lean
```

The resulting canonical text preserves the ordered gas checkpoints.

```text
evm-lang/1 osaka message
charge 3
return gas 0 0x0000002a
```

The expression language uses a canonical, fully parenthesized infix syntax.
Names are `x` followed by a natural number. `let (x0) = value; body` binds a
value inside `body`. A nested binding may shadow it locally. Duplicate names
within a tuple are rejected. The wildcard `_` still consumes a component.
A conditional checks the kinds and scope of both arms, then evaluates only
the selected arm. An expression document must end with a byte value after
`return gas N` or `revert gas N`.

| Operation | Meaning |
| --- | --- |
| `slice(xs, offset, count)` | Requires the whole interval, including a valid start for an empty interval. |
| `slice_zero_padded(xs, offset, count)` | Supplies zeros to the right. |
| `slice_clamped(xs, offset, count)` | Returns only available bytes. |
| `with_bytes(xs, offset, value)` | Replaces existing bytes and preserves length. |
| `(xs ++ ys)` | Concatenates immutable values. |
| `pack_bits<...>`, `unpack_bits<...>` | Most significant field first, exactly 256 bits total. Each signed or unsigned field may occupy 1–256 bits. A `bool` takes one bit. |
| `pack_bytes<...>`, `unpack_bytes<...>` | Big-endian numeric fields of 8–256 bits in byte increments, 20-byte addresses, exact-length `bytesN` fields and an optional final `bytes` tail. |
| `evm.sar(shift, value)`, `evm.signextend(byte_index, value)` | Explicit signed operations. Ordinary arithmetic remains 256-bit. |

Numeric packing takes the low bits. Signed unpacking sign-extends the selected
two's-complement field. `int256(-2)` is a signed literal. Infix shifts take
the value first. `evm.addmod` and `evm.mulmod` use the full intermediate,
including the EVM zero-modulus rule. The Lean API also exposes
`Octets.build`, `snapshotCopy` and `copyForward` for constructing values while
distinguishing a snapshot from a sequence of overlapping writes.

### Validation boundary

- `EvmLang.Pure.parseWhole` requires a complete canonical document, valid
  lexical bindings and layouts, a consistent result kind, and successfully
  established bounds at executed use sites. Failure rejects a proposed
  document. It cannot insert a new EVM exception or silently clip a write.
- The expression front end admits at most 262,144 UTF-8 bytes, 4,096 charge
  rows, 2,048 expression tokens and 128 levels of expression parsing.
  A cumulative limit of 65,536 bytes bounds the estimated work of materializing
  byte values, including intermediate copies. It is checked before padded
  allocation. These tool limits have no effect on EVM gas or arithmetic.
  The unbounded reference evaluator is for trusted in-memory values.
- `Pure.canonical` and `Pure.reparse` establish exact text and AST round trips
  for accepted documents. `Pure.Document.printChecked_sound` binds every
  successful checked print to a full reparse with the same executable core.
  `Pure.normalize_sound` proves that the normalized text reparses as that
  core and preserves the complete execution result at every entry.
- This package establishes a language-level result. A source certificate
  still requires a separate proof in the base repository against the actual
  bytecode. The expression grammar currently covers closed values with
  explicit resource checkpoints. Reading mutable storage, external calls,
  general loops, symbolic calldata and new gas plans require additional
  semantics and source-level evidence.

Run `lake env lean tests/ExpressionText.lean` for executable parser,
acceptance, rejection and allocation-budget checks. General range and
layout properties are verified during `lake build`.
