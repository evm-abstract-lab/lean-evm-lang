# Lean EVM Lang

A typed language for independently executable decompiler text. Version 1 describes a single Osaka message frame with ordered gas checkpoints, a normal stop, or a return/revert of immutable bytes. This package depends on the pinned EVM model for the public entry/precompile configuration. It has no decompiler or HIR dependency.

```text
evm-lang/1 osaka message
charge 2
charge 2
stop gas 0
```

Each line checks the remaining gas before continuing. With 3 gas this example fails at the second charge. With 10 it stops with 6 remaining. An active precompile at the supplied code address takes protocol precedence at entry. The high interpreter receives the message configuration, calldata and entry gas.

`return gas 0 0x01` returns one byte. The bytes grammar also supports `pad_slice 0x1234 1 3` for the three immutable bytes `340000`. Costs and slice bounds are decimal naturals. Canonical text has one ASCII space between words, lowercase hexadecimal bytes and no trailing newline. Every accepted string is a complete canonical document. `EvmLang.parse_pretty` and `EvmLang.pretty_of_parse` prove the two directions. The located printer returns half-open UTF-8 offsets for statement, resource and value occurrences.

Run `lake build` using the checked-in toolchain and lockfile. The [base repository](https://github.com/evm-abstract-lab/lean-evm-decompiler-base) checks whether a given source implements a document. The [decompiler](https://github.com/evm-abstract-lab/lean-evm-decompiler) owns recovery and artifact delivery.
