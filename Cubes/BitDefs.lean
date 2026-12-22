module

public import Cubes.Base

@[expose] public section

namespace Cubes

/-- Add any of `2^k` equally spaced offsets, starting at zero. -/
def intervalBits (bits stride : Nat) : Nat → Nat
  | 0 => bits
  | k + 1 =>
    let layer := intervalBits bits stride k
    layer ||| (layer <<< (2^k * stride))

/-- Add a cube from one of the first `widthCount` block lengths, or add zero. -/
def cubeShiftBits (bits : Nat) : Nat → Nat
  | 0 => bits
  | k + 1 =>
    let stride := step (2^(k+1))
    let layer := intervalBits bits stride k
    cubeShiftBits bits k ||| (layer <<< (2^k * stride))

/-- Encode sums of at most `rounds` cubes from the first `widthCount` block lengths. -/
def sumBits (widthCount : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => cubeShiftBits (sumBits widthCount k) widthCount

end Cubes
