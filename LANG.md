# Structured Osaka message language

A document describes one message execution, including nested calls. The main
expression starts immediately after any function declarations. The interpreter
takes an explicit execution environment, account map, accrued substate and
natural-number gas budget. The pinned model dispatches an active precompile
at the supplied code address before entering the main expression.

## Entry budget

The final header word is mandatory. The default `evm64` policy admits
`0 ≤ gas < 18446744073709551616` at fresh invocation. The alternative
`unrestricted` admits every natural number. Use `d.runChecked` to enforce
this policy before the first step. Rejection returns `none`, with no EVM
events or fabricated exception. The transition system and `d.run` remain
defined for **all** budgets, including those excluded by the header. Neither
policy changes child calls, available gas or any individual charge.

## One document, two projections

The formal text for hashing 32 zero bytes can carry an ordered fee plan
on the return expression.

```text
evm-lang osaka message evm64
@gas(3, 2, memory(30, 0, 32, 6), 2, 3, 3, 2, 0) return evm.keccak256(bytes.zeros(32))
```

The reading projection shows the computation.

```rust
return evm.keccak256(bytes.zeros(32))
```

At an ordinary entry with empty memory, the memory rule costs
`30 + 3 + 6 = 39`. The checkpoints together consume 54 gas. Prefixing two
payments of 2 leaves the reading unchanged but raises the required gas to
58. The complete file carries enough information to distinguish the two.

In Lean, import `EvmLang.Check` and use the `EvmLang.High` namespace.

| API | Contract |
| --- | --- |
| `parseRaw text` | Recognizes a complete canonical file, including the exact header and attributes. |
| `parseWhole text` | Also checks scope, primitive names, types, function purity and frame exits. |
| `d.exportText` | Returns a file only after checking validity and reparsing to exactly `d`. |
| `d.reading` | Projects visible pieces of that same syntax tree. |
| `d.located true` / `d.located false` | Returns the formal / reading text with half-open UTF-8 byte spans. |
| `d.run input budget` | Executes at most `budget` machine transitions. The separate `input.gas` governs the represented frame. |

`roundtrip` proves accepted exports recover the exact document, including
fees and code data. `exact_replay` gives equality of the reading, initial
machine, transition function and bounded runner after a successful replay.
Source equivalence requires a separate certificate in the base repository.
The examples here are language programs, with no claim about a particular
decompiler or input bytecode.

## ABI windows

* `abi.packed_store<T...>(before, p0, word0, ...)` returns the image
  after writing one complete big-endian 32-byte word at each supplied
  address in order. Each type describes a prefix of that word. With two
  addresses separated by 20 bytes, the second word overwrites the last 12
  bytes of the first and its own trailing 12 bytes remain observable.
* `abi.packed_window<address, address>(image, start, count)` reads two
  20-byte fields from one snapshot when count is 40. Other lengths use
  the requested zero-padded slice. A layout cannot change the bytes.
* `abi.error_copy_window(before, p, ascii"BAD", start, count)` projects
  the requested bytes after writing the Error(string) selector word,
  offset 32, length 3 and three message bytes at offsets 0, 4, 36 and 68.
  Its `abi.error_words_window` counterpart writes whole padded message
  words. A copy preserves any old bytes after the message. Each field
  address wraps as a word. Each individual write proceeds linearly.
  Reloaded start and count remain explicit because writes may alias a cursor.
* In these two error operators only, a message made of printable ASCII
  without a double quote, backslash or `@` has the canonical spelling
  `ascii"..."`. All other payloads keep their exact hexadecimal spelling.

## File grammar

- Begin with `evm-lang osaka message evm64` or `evm-lang osaka message unrestricted` and a single LF. An optional
  `@code(hex"…")` line supplies explicit code **as data**, for example to
  `evm.codesize()` and the immutable `evm.code()` snapshot. Its default is empty. The main
  expression is never dispatched by looking up an opcode in that field.
- The file has zero or more `fn` definitions, each followed by a blank
  line, then one main expression. Blocks use four spaces per level.
  Use a semicolon and LF **between** successive expressions. Omit any
  trailing semicolon, space or final newline, including when copying a
  fenced example from this page.
- Local names are `x0`, `x1`, … and functions are `f0`, `f1`, ….
  Natural lengths and small unsigned words use decimal. Unsigned words
  from 65,536 through 2^256 − 1 use minimal lowercase `0x` hexadecimal,
  so selectors, address masks and digests can be compared to disassembly.
  Bytes use pairs
  of lowercase hexadecimal digits inside `hex"…"`. Empty bytes are `hex""`.
- Each infix operation has its own parentheses, e.g.
  `((x0 + 1) << 8)`. Primitive arguments and field lists use comma-space
  separators. A block in operand position delimits a local sequence.
- `Document.pieces` assigns the main expression path `[0]` and function
  bodies `[1]`, `[2]`, … in declaration order. A child appends its
  zero-based index. Distinct nodes can share one visible span, for example
  a fee annotation and its operand. Recompute byte positions for each
  projection. These spans identify syntax, not HIR or bytecode origins.

## Types, scopes and control flow

`uint256` is the ordinary numeric type. Arithmetic wraps according to the EVM
operation. `int256(-2)` supplies a signed interpretation of a 256-bit pattern.
Signed division, comparison and shifts use explicit `evm.sdiv`, `evm.slt`,
`evm.sgt`, `evm.sar` and related primitives. `bool` is distinct from numeric
0 and 1. `length` uses mathematical naturals, e.g. `length(32)`.
`length.to_uint` requires a representable result. `bytes` values are immutable.
`unit` has the single value `()`. `never` denotes no normal result.

```text
evm-lang osaka message evm64
fn f0(x0: uint256, x1: bytes) -> bytes {
    build_bytes x2 = x1 {
        for x3 in 0..<x0 {
            x2 = append(x2, pack_bytes<uint8>(x3))
        }
    }
}

let x0 = f0(3, hex"aabb");
return x0
```

The builder starts with `x1` and returns its final local byte value. Here
the result is `hex"aabb000102"`. An earlier binding retains its own snapshot.
The following program illustrates a value-producing loop and lexical mutation.

```text
evm-lang osaka message evm64
mut x0 = 0;
let x1 = loop -> uint256 {
    if (x0 == 3) {
        break x0
    } else {
        x0 = (x0 + 1);
        continue
    }
};
return pack_bytes<uint8>(x1)
```

- `let` introduces an immutable local in the remaining block. `mut` permits
  assignment. A nested scope may shadow a name. Tuple destructuring consumes
  one component per binder. `_` discards any component. Duplicate named
  binders in one pattern are rejected.
- Arguments and operands evaluate left to right. `if` evaluates only the
  selected arm. `&&` and `||` short-circuit. Both arms are statically
  checked. A terminating arm contributes no normal result type.
  A conditional with an empty passing arm prints as a guard. In
  `unless condition { ... }` the body runs when the condition is false.
  In `if condition { ... }` the body runs when it is true. The omitted
  arm evaluates to unit. Parsing restores both arms at their original
  positions, including for a metered condition.
- `while` and zero-based `for` produce `()`. `loop -> T` accepts `break`
  with a value of type `T`, including tuple results such as `(bytes, bool)`.
  Write `break ()` for a unit result. `continue` resumes the nearest loop.
  Neither can cross a function boundary. `loop -> never` has no normal break.
- A function body yields its tail expression. It can use local mutation,
  pure operations, explicit parameters and previously declared functions.
  It cannot access implicit environment values, storage or other contracts,
  or perform a frame exit. Its extraction adds no automatic call fee.
- The main expression must have no normal result. `stop`, `invalid`,
  `return bytesExpr` and `revert bytesExpr` end the frame. The reading
  omits `-> unit` and `-> never` result annotations.
- Exceptional exits `evm.bad_jump()`, `evm.bad_branch()` and
  `evm.stack_underflow(minimum)` identify faults on a path that has
  already been selected. None accepts a destination or transfers control.
  The first two require 8 and 10 gas respectively. Below the applicable
  threshold they report out of gas. The exit event retains the gas at the
  start of the failing operation in either case.

A comparison used as a numerical value can be made explicit with
`bool.word(test)`. Its Boolean input produces the 256-bit word 1 for
true and 0 for false. Conditions can consume a Boolean directly.

## ABI word reads

`abi.head(i)` reads a 32-byte big-endian word starting at byte
`4 + 32 * i` in the message data. The word index starts at zero.
Require the byte offset to fit in a word. A static tuple can occupy
several head words. A dynamic head word can hold a relative offset.

`abi.element(data, i)` and `abi.field(base, i)` select a word relative
to an explicit **byte** position. For an array, `data` is the start of
the payload following any length word. For a record, `base` is the
start of its field area. Each read uses `(32 * i + base) mod 2^256`
as the start and pads missing bytes on the right. Each charges the
CALLDATALOAD fee. Any source multiplication and addition have separate
resource annotations. These operations do not validate offsets, length,
bounds or a function signature.

`cast<address>(x)` keeps the low 160 bits of a numeric word, including
on input with nonzero high bits. Strict decoding uses `abi.decode` and
has different padding requirements.

## Byte values and shared buffers

A message with a shared byte builder declares `mut buffer = hex"";` once
before its main expression. Each assignment replaces that binding with a
new byte string. The RHS evaluates first, so overlapping copies always
read the old value. A local `let` retains the snapshot it captured. Use
local immutable byte values whenever the data is already known.

```text
evm-lang osaka message evm64
mut buffer = hex"";
buffer = overlay(buffer, 0, pack_bytes<uint256>(evm.callvalue()));
let x0 = buffer;
buffer = overlay(buffer, 1, hex"ff");
return (x0 ++ buffer)
```

`overlay(base, start, data)` returns the complete updated value. It keeps
the old suffix, fills gaps with zeros and grows to fit nonempty data.
An empty overlay preserves the value at any start. `with_bytes` checks
that the whole edit fits the existing value. A frame can unpack a typed
word from a slice, hash the slice, or return bytes directly. Assertions
about a previous write require separate producer evidence.

`BufferView` denotes a shared range in the named builder. A
`buffer.view(start, count)` expression records its two bounds and an
interaction resolves the view against the current builder. The full
snapshot and a view therefore have different types. The view keeps an
unmaterialized range available even for a failing call with a huge input.
Pure function bodies cannot read or reassign the message builder.

## Data and effects

```text
evm-lang osaka message evm64
let x0 = slot.mapping(2, evm.caller());
let x1 = evm.sload(x0);
let (x2, _, x3) = unpack_bits<uint112, uint112, uint32>(x1);
if (x3 != 0) {
    evm.sstore(x0, with_field.at2<uint112, uint112, uint32>(x1, 0));
    return pack_bytes<uint112>(x2)
} else {
    revert hex""
}
```

The first bit field is the most significant. A bit layout covers exactly
256 bits. Signed and unsigned field widths are 1–256 bits and `bool` occupies
one bit. Byte layouts use big-endian numeric fields in whole bytes,
20-byte `address`, exact `bytesN` and an optional final `bytes` tail.
`field.atN` and `with_field.atN` use zero-based indices. `slot.mapping`,
`slot.array` and other slot operations compute positions only. Reads,
bounds checks and writes remain explicit.

```text
evm-lang osaka message evm64
let x0 = (hex"a9059cbb" ++ abi.encode<address, uint256>(evm.caller(), 1));
let (x1, x2) = evm.call(2300, 42, 0, x0);
if x1 {
    return x2
} else {
    revert x2
}
```

An explicit selector prefixes the application binary interface (ABI)
encoding. `evm.call(gas, target, value, data)` yields the success bit and
complete immutable return-data snapshot, even on failure. The explicit
`if` here propagates failure. When both the input and the reply destination
are live, `evm.call_into(gas, target, value, inputView, outputView)` takes
two typed builder views. It installs at most the reply prefix that fits,
preserves any untouched suffix and returns the full reply. CALLCODE,
STATICCALL and DELEGATECALL have corresponding `_into` forms. The
`evm.emit0` through `evm.emit4` effects accept a view followed by topics.
The `evm.log0` through `evm.log4` forms consume immutable byte strings.

Use `evm.create(value, initCode)` or `evm.create2(value, initCode, salt)`
with immutable bytes. The corresponding `evm.create_from(value, initView)`
and `evm.create2_from(value, initView, salt)` take a view of the shared
builder when its expansion cost matters. Both forms yield an address word
(zero on failed creation) and the caller's return data. Entering init code
suspends the caller until the child finishes. An exceptional parent exit
has no result. `evm.selfdestruct(beneficiary)` ends the frame.

`evm.calldata()`, `evm.code()` and `evm.returndata()` are immutable snapshots.
`evm.accountCode(address)` also warms the accessed account. `evm.gas()`
reads the remaining gas. `resource.paid_words()` reads the expansion
high-water mark as a word count. It may differ from the materialized length
of the builder even when no values are ever assigned.

Binding both outputs to a single name, as in
`let x1 = evm.call(2300, 42, 0, x0)`, keeps a `CallResult`. Use
`reply.success(x1)`, `reply.data(x1)`, or
`let (x2, x3) = reply.unpack(x1)` to inspect it. These projections do not
call the target again or read a later return buffer. A
`reply_literal(false, hex"abcd")` is only a data value. It cannot create
an interaction event.

| Value operation | Behavior |
| --- | --- |
| `slice`, `slice_zero_padded`, `slice_clamped` | Require the full range, supply missing zeros, or keep only available bytes, respectively. |
| `with_bytes` and `with_byte` | Overwrite existing bytes only. Even an empty write requires a valid start. |
| `snapshot_copy` and `copy_forward` | Copy a snapshot or perform sequential overlapping writes. |
| `view.read`, `view.write` | Access an explicit window. Pass the updated buffer version to subsequent reads. |
| `len`, `length.add`, `exact.slice` | Use natural lengths and offsets without EVM wraparound. |
| `abi.decode` and `abi.is_canonical` | Strict decoding and a separate Boolean canonicality test over the specified fields. |

See [Values.lean](EvmLang/Values.lean) for pure primitives and
[Native.lean](EvmLang/Native.lean) for environmental reads, storage,
logs, account reads, calls and creation.

## Resource rules and validation

`@gas(...)` attaches checkpoints **before** its operand. Each execution
pays the ordered rules at that position. A repeated loop body pays per
iteration. Place the annotation inside an arm to pay only on that path.
A rule can read a local operand without performing a hidden EVM operation.

| Checkpoint | Meaning |
| --- | --- |
| `3` | Fixed natural payment. |
| `amount(x0)` | Pay a numeric or length local. |
| `branch(x0, 3, 2)` | Select a fixed payment using a Boolean local. |
| `memory(30, x0, x1, 6)` | Base, offset, size and rate per rounded-up 32 bytes, plus expansion from the current high-water mark. |
| `ranges(3, x0, x1, x2, 3)` | One expansion and copying charge for two overlapping or disjoint regions of length x2. |
| `reply_range(3, x0, x1, x2, 3)` | Check base gas, validate the reply range starting at x1, then price the destination x0 and copy. |
| `account_range(100, x0, x1, x2, 3)` | Include the cold surcharge for x0 in the expansion and copy price before reading its code. |
| `exponent(10, x0)` | Base plus the Osaka exponent-byte cost. |

The native effect rules perform their own EVM charges. Avoid double
charging a native instruction. Pure value operations, structural control
and logical byte snapshots add no automatic fee. Account for any source
charges at their original logical positions. The separate source proof
must check that schedule, including possible out-of-gas failures.

Braces delimit blocks. Indentation increases four spaces per level up to
32 spaces, so deeply nested conditions use bounded whitespace per line.
The parser accepts up to 16 MiB of input, 2,097,152 post-header tokens, 1,024
declarations and 4,096 entries per delimited list. It budgets 2,048 levels
for nested expressions and 2,048 consecutive resource attributes on one
operand. Successive statements in a block share one nesting level. Parsing
and type checking consume no message gas and do not execute the program.
A runtime precondition violation, such as an out-of-range strict slice,
can leave a well-typed program stuck. A valid source certificate must
exclude such behavior. A runner budget exhausted before completion is
reported separately as `incomplete`. Running large untrusted programs
also needs host resource limits, since one transition may materialize a
large byte value.

Run `lake build` and `lake env lean tests/Codec.lean` to test canonical
round trips, malformed files, projections and a literal kernel replay.

## Layout declarations and aliasing

A Lean `PackedLayout` declares ordered, uniquely named fields with a
complete 256-bit layout. The compiler of a declaration is local to the
language. It emits the label, exact index and full vector at each use,
for example `field.middle.at1<uint112, uint112, uint32>(x0)`.
`PackedLayout.expansion` verifies the index and expansion. The companion
`with_field.middle.at1` computes a complete replacement value using the
same old snapshot. The spelling alone cannot establish a business meaning.

Likewise `Location.expand` elaborates a named mapping, array or member
into explicit slot expressions such as `slot.mapping.balances(3, x0)`.
The root and key remain visible. The label has no influence on the numeric
result. An access still needs an explicit `evm.sload` or `evm.sstore`.
The language assumes no hash collision or aliasing property. See
[the layout and execution checks](tests/Structured.lean).
