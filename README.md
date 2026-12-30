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
printf '%s' 'evm-lang osaka message evm64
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
These are tool limits. The default file header admits fresh entries with `gas < 2^64`.
Use `evm-lang osaka message unrestricted` to admit any natural-number
budget. Check a budget without executing with
`lake env lean --run LangMain.lean admit 18446744073709551616 < hash.evm`.
The underlying formal transition system still supports all budgets.
`Document.preview_exact` connects a successful preview to the reference
runner. Use host resource isolation for untrusted files. The optional pure
budget does not bound the cost of arbitrary nested EVM programs.

## One language

The message body computes with typed byte strings, pure slices and explicit
updates to a shared byte builder. A call can take an immutable payload or
typed input and reply views. The [language reference](LANG.md#byte-values-and-shared-buffers)
shows their different snapshot and aliasing behavior.

The only syntax tree is `High.Document`. Every operation, including pure
arithmetic, uses its expression grammar. `parseWhole` consumes the exact
formal file. `Document.reading` is its human-readable projection.
See [compact programs](LANG.md#compact-programs) for single-use bindings,
checked error frames, storage header lengths and loop transfers.
Lock the language commit and the EVM dependency with exported evidence.

Conditionals use `if` with an optional `else`. An omitted false arm evaluates
to unit. To run a block on failure, write `if !(x0) { invalid }`
when `x0` is a Boolean. An explicit true arm of `()` remains visible when the
false arm does work.

Files using the previous inverse guard spelling must be checked with their
original language revision. Regenerate them from the source with the updated
producer before comparing canonical bytes or offsets. There is no dialect
negotiation or compatibility parser.
