import EvmLang.Values

open EvmLang EvmLang.High EvmSemantics

-- The last two bytes of a 256-bit EVM integer survive this big-endian pack.
#guard valueEval "pack_bytes" [.uint 16] [.uint 0x12345] = some [.bytes [0x23,0x45]]
#guard valueEval "pack_bytes" [.sint 16] [.sint (.ofSignedInt (-2))] = some [.bytes [255,254]]
#guard valueEval "pack_bytes" [.boolean] [.boolean true] = none
#guard valueEval "pack_bytes" [.fixed 2] [.bytes [1]] = none
#guard valueEval "unpack_bytes" [.uint 8,.tail] [.bytes [4]] = some [.uint 4,.bytes []]
#guard valueEval "unpack_bytes" [.uint 8] [.bytes [4,5]] = none
#guard valueSignature "unpack_bytes" [.tail,.uint 8] = none
#guard valueEval "cast" [.sint 8] [.uint 128] = some [.sint (.ofSignedInt (-128))]
#guard valueEval "evm.slt" [] [.sint (.ofSignedInt (-128)),.uint 1] = some [.uint 1]
#guard valueEval "evm.sar" [] [.uint 1,.sint (.ofSignedInt (-4))] =
  some [.uint (.ofSignedInt (-2))]

-- Position zero is the high field. Updating a field neither rereads storage
-- nor clears its neighbours. Truncation applies only to the selected width.
private def fields : List Field := [.uint 112,.uint 112,.uint 32]
private def x : UInt256 := .ofNat (2^144 + 2 * 2^32 + 3)
#guard valueEval "unpack_bits" fields [.uint x] = some [.uint 1,.uint 2,.uint 3]
#guard valueEval "field.at1" fields [.uint x] = some [.uint 2]
#guard valueEval "with_field.at1" fields [.uint x,.uint (.ofNat (2^112 + 4))] =
  some [.uint (.ofNat (2^144 + 4 * 2^32 + 3))]
#guard valueEval "with_field.at1" [.uint 255,.boolean] [.uint 2,.boolean true] =
  some [.uint 3]
#guard valueEval "field.at1" [.uint 255,.boolean] [.uint 2] = some [.boolean false]
#guard valueEval "with_field.at1" [.uint 255,.boolean] [.uint 2,.uint 1] = none
#guard valueSignature "field.at3" fields = none
#guard valueSignature "field.at01" fields = none
#guard valueSignature "with_field.at0" [.uint 255] = none
#guard valueSignature "+" [.uint 256] = none

-- The source integer arithmetic wraps, exact byte arithmetic does not.
private def maxUint : UInt256 := .ofNat (2^256 - 1)
#guard valueEval "+" [] [.uint maxUint, .uint 1] = some [.uint 0]
#guard valueEval "length.add" [] [.length (2^256 - 1),.length 1] = some [.length (2^256)]
#guard valueEval "length.to_uint" [] [.length (2^256)] = none
#guard valueEval "length.to_uint" [] [.length (2^256 - 1)] = some [.uint maxUint]
#guard valueEval "len" [] [.bytes [4,5]] = some [.length 2]
#guard valueEval "+" [] [.uint 1,.length 2] = none
#guard valueEval "exact.slice" [] [.bytes [4,5],.length 2,.length 0] = some [.bytes []]
#guard valueEval "exact.slice" [] [.bytes [4,5],.length 3,.length 0] = none
#guard valueEval "exact.slice_clamped" [] [.bytes [4,5],.length (2^256),.length 1] =
  some [.bytes []]
#guard valueEval "exact.slice_zero_padded" [] [.bytes [4,5],.length (2^256),.length 2] =
  some [.bytes [0,0]]
#guard valueEval "with_byte" [] [.bytes [4,5],.uint 2,.uint 9] = none
#guard valueEval "with_byte" [] [.bytes [4,5],.uint 1,.uint 0x109] = some [.bytes [4,9]]
#guard valueEval "with_bytes" [] [.bytes [4,5],.uint 3,.bytes []] = none

-- Read overlapping windows from the updated buffer, then verify that the
-- old snapshot is still usable and no window can perform a partial write.
private def b : Scalar := .bytes [1,2,3,4]
private def windows : Option (List Scalar) := do
  let [next] ← valueEval "view.write" [] [b,.uint 1,.uint 2,.uint 1,.bytes [9]] | none
  let [old] ← valueEval "view.read" [] [b,.uint 2,.uint 2,.uint 0,.uint 2] | none
  let [now] ← valueEval "view.read" [] [next,.uint 2,.uint 2,.uint 0,.uint 2] | none
  return [old, now]
#guard windows = some [.bytes [3,4],.bytes [9,4]]
#guard valueEval "view.write" [] [b,.uint 1,.uint 2,.uint 1,.bytes [9,8]] = none
#guard valueEval "snapshot_copy" [] [b,.uint 0,.uint 1,.uint 3] = some [.bytes [1,1,2,3]]
#guard valueEval "copy_forward" [] [b,.uint 0,.uint 1,.uint 3] = some [.bytes [1,1,1,1]]
#guard valueEval "copy_forward" [] [b,.uint 0,.uint 1,.uint maxUint] = none

-- Fixed, dynamic and empty ABI fields. Noncanonical data does not create
-- an implicit revert: interpreting it requires an explicit control path.
private def abiFields : List Field := [.address,.sint 16,.fixed 2,.tail,.boolean,.tail]
private def abiArgs : List Scalar :=
  [.uint 0x1234,.sint (.ofSignedInt (-2)),.bytes [0xab,0xcd],.bytes [1,2],.boolean true,.bytes []]
private def abiData : Octets :=
  be32 0x1234 ++ be32 (.ofSignedInt (-2)) ++ [0xab,0xcd] ++ List.replicate 30 0 ++
  be32 192 ++ be32 1 ++ be32 256 ++ be32 2 ++ [1,2] ++ List.replicate 30 0 ++ be32 0
#guard valueEval "abi.encode" abiFields abiArgs = some [.bytes abiData]
#guard valueEval "abi.decode" abiFields [.bytes abiData] = some abiArgs
#guard valueEval "abi.decode" abiFields [.bytes (abiData ++ [0])] = none
#guard valueEval "abi.encode" [.address] [.uint (.ofNat (2^160))] = none
#guard valueEval "abi.decode" [.boolean] [.bytes (be32 2)] = none
#guard valueEval "abi.decode" [.tail] [.bytes (be32 32 ++ be32 maxUint)] = none
#guard valueEval "abi.decode" [.tail,.tail] [.bytes (be32 64 ++ be32 64 ++ be32 0)] = none
#guard valueEval "abi.is_canonical" [.uint 8] [.bytes (be32 256)] = some [.boolean false]

-- Executable regression against the actual hash implementation. In proofs
-- use the reference symbol (Slot.mapping_expansion), not this concrete vector.
private def hashZero : UInt256 :=
  0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563
#guard (do
    let zeros ← valueEval "bytes.zeros" [] [.uint 32]
    valueEval "evm.keccak256" [] zeros) = some [.bytes (be32 hashZero)]
#guard valueEval "slot.array" [] [.uint 0,.uint 1] = some [.uint (hashZero + 1)]
#guard valueEval "slot.packed" [.uint 24] [.uint 0,.uint 12] =
  some [.uint (hashZero + 1),.uint 48]
#guard valueEval "slot.mapping" [] [.uint 7,.uint 3] =
  some [.uint (digest (be32 3 ++ be32 7))]
#guard valueEval "slot.offset" [] [.uint maxUint,.uint 1] = some [.uint 0]

-- Purity boundary: address calculation works here, access never does.
#guard valueSignature "evm.sload" [] = none
#guard valueSignature "evm.gas" [] = none
#guard valueSignature "evm.call" [] = none
#guard valueSignature "token.transfer" [] = none

-- Hosts can preflight an untrusted single operation without materializing
-- an impossible object or treating tool limits as an EVM failure.
#guard match valueEvalWithin 64 "bytes.zeros" [] [.uint maxUint] with
  | .error n => n == 2^256 - 1
  | _ => false
#guard match valueEvalWithin 64 "exact.slice_zero_padded" []
    [.bytes [3],.length 0,.length (2^260)] with
  | .error n => n == 2^260 + 1
  | _ => false
#guard match valueEvalWithin 2 "bytes.zeros" [] [.uint 2] with
  | .ok (some [.bytes [0,0]]) => true
  | _ => false

#guard valueEval "cast" [.address] [.uint (.ofNat (2^160 + 7))] = some [.uint 7]
#guard valueEval "cast" [.address] [.bytes [1]] = none

#guard valueEval "bool.word" [] [.boolean true] = some [.uint 1]
#guard valueEval "bool.word" [] [.boolean false] = some [.uint 0]
#guard valueEval "bool.word" [] [.uint 1] = none
