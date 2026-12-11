import EvmLang

open EvmLang

/- These tests run the actual text path, including tokenization and the
   materialization limit. The general correctness theorems cover successful
   results. These regressions check which inputs are accepted or rejected. -/
private def document (body : String) : String :=
  Pure.header ++ "\ncharge 3\nreturn gas 0 " ++ body

private def produces (expr hex : String) : Bool :=
  Pure.normalize (document expr) == some (header ++ "\ncharge 3\nreturn gas 0 " ++ hex)

private def rejected (expr : String) : Bool :=
  (Pure.normalize (document expr)).isNone

#guard produces "let (x0, _, x1) = unpack_bits<uint112, uint112, uint32>(42); if (x1 != 0) { pack_bytes<uint32>(x1) } else { hex\"\" }" "0x0000002a"
#guard produces "let (x0) = pack_bits<uint248, int8>(0, 128); let (_, x1) = unpack_bits<uint248, int8>(x0); pack_bytes<int16>(x1)" "0xff80"
#guard produces "let (x0, x1) = unpack_bytes<int8, bytes>(hex\"ff1122\"); pack_bytes<int16, bytes>(x0, x1)" "0xffff1122"
#guard produces "let (x0) = 2; pack_bytes<uint8, uint8>(let (x0) = 1; x0, x0)" "0x0102"
#guard produces "pack_bytes<uint16>(evm.addmod(int256(-1), 1, 3))" "0x0001"
#guard produces "pack_bytes<uint16>((int256(-1) + 1))" "0x0000"
#guard produces "with_bytes(hex\"aabbccdd\", 1, hex\"99\")" "0xaa99ccdd"
#guard produces "slice_zero_padded(hex\"aabbcc\", 1, 4)" "0xbbcc0000"
#guard produces "slice_clamped(hex\"aabbcc\", 1, 4)" "0xbbcc"
#guard produces "slice(hex\"aabbcc\", 3, 0)" "0x"
#guard produces "if true { hex\"01\" } else { slice_zero_padded(hex\"00\", 0, int256(-1)) }" "0x01"
#guard rejected "slice(hex\"aabbcc\", 4, 0)"
#guard rejected "with_bytes(hex\"aabb\", 1, hex\"ff00\")"
#guard rejected "pack_bytes<bytes2>(hex\"00\")"
#guard rejected "pack_bytes<bool>(true)"
#guard rejected "pack_bytes<uint16>(pack_bits<uint8>(1))"
#guard rejected "if true { hex\"01\" } else { x99 }"
#guard rejected "let (x0, x0) = unpack_bytes<uint8, uint8>(hex\"0102\"); hex\"\""
#guard rejected "hex\"ab\" garbage"
#guard rejected "slice_zero_padded(hex\"00\", 0, int256(-1))"
#guard rejected "let (x0) = slice_zero_padded(hex\"00\", 0, 40000); slice_zero_padded(hex\"01\", 0, 40000)"
#guard (parseWhole (document "hex\"ab\"")).isNone
#guard (Pure.parseWhole (document "hex\"ab\"" ++ "\n")).isNone
