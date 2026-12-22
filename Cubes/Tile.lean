module

public import Cubes.Round

@[expose] public section

namespace Cubes

/-!
An entire tile is certified by the value of each facet at two scales.
The lower inequalities use the corner `(u, V, L)` and the upper ones use
`(U, v, R)`. At each corner the scaled facet is affine in `1/x`.
-/

/-- Endpoint inequalities for the tile with four active scales. -/
def test4 (u U v V L R s t a b c f : Nat) : Bool :=
  Nat.ble 112 (62*a) &&
  Nat.ble 180 (126*b) &&
  Nat.ble 70 (254*c) &&
  Nat.ble 2 (1022*f) &&
  Nat.ble (3*V + 384*t + 1536*c + 215040*f) (L + 2*u + 256*s) &&
  Nat.ble (3*V + 386*t + 1536*c + 215040*f + 420) (L + 2*u + 262*s) &&
  Nat.ble (R + 2*U + 256*s) (3*v + 384*t + 3072*c + 430080*f) &&
  Nat.ble (R + 2*U + 262*s + 420) (3*v + 386*t + 3060*c + 429660*f) &&
  Nat.ble (5*V + 640*t + 184320*f) (L + 4*u + 512*s + 512*b) &&
  Nat.ble (5*V + 642*t + 184320*f + 360) (L + 4*u + 522*s + 508*b) &&
  Nat.ble (R + 4*U + 512*s + 256*b) (5*v + 640*t + 368640*f) &&
  Nat.ble (R + 4*U + 522*s + 256*b + 360) (5*v + 642*t + 368280*f) &&
  Nat.ble (6*V + 768*t + 192*a + 172032*f) (L + 8*u + 1024*s) &&
  Nat.ble (6*V + 770*t + 192*a + 172032*f + 336) (L + 8*u + 1036*s) &&
  Nat.ble (R + 8*U + 1024*s) (6*v + 768*t + 384*a + 344064*f) &&
  Nat.ble (R + 8*U + 1036*s + 336) (6*v + 770*t + 378*a + 343728*f) &&
  Nat.ble (17*V + 2176*t) (L + 16*u + 2048*s + 3584*b + 18432*c) &&
  Nat.ble (17*V + 2178*t + 2520) (L + 16*u + 2082*s + 3556*b + 18360*c) &&
  Nat.ble (R + 16*U + 2048*s + 1792*b + 9216*c) (17*v + 2176*t) &&
  Nat.ble (R + 16*U + 2082*s + 1792*b + 9216*c + 2520) (17*v + 2178*t) &&
  Nat.ble (18*V + 2304*t + 960*a) (L + 32*u + 4096*s + 12288*c) &&
  Nat.ble (18*V + 2306*t + 960*a + 1680) (L + 32*u + 4132*s + 12240*c) &&
  Nat.ble (R + 32*U + 4096*s + 6144*c) (18*v + 2304*t + 1920*a) &&
  Nat.ble (R + 32*U + 4132*s + 6144*c + 1680) (18*v + 2306*t + 1890*a) &&
  Nat.ble (20*V + 2560*t + 2880*a + 3584*b) (L + 64*u + 8192*s) &&
  Nat.ble (20*V + 2562*t + 2880*a + 3584*b + 5040) (L + 64*u + 8232*s) &&
  Nat.ble (R + 64*U + 8192*s) (20*v + 2560*t + 5760*a + 7168*b) &&
  Nat.ble (R + 64*U + 8232*s + 5040) (20*v + 2562*t + 5670*a + 7112*b)

/-- Endpoint inequalities for five active scales with scale 16 at the top. -/
def test16 (u U v V L R s t a b c e f : Nat) : Bool :=
  Nat.ble 16 (62*a) &&
  Nat.ble 44 (126*b) &&
  Nat.ble 42 (254*c) &&
  Nat.ble 16 (510*e) &&
  Nat.ble 2 (1022*f) &&
  Nat.ble (3*V + 384*t + 1536*c + 21504*e + 215040*f) (L + 2*u + 256*s) &&
  Nat.ble (3*V + 386*t + 1536*c + 21504*e + 215040*f + 672) (L + 2*u + 262*s) &&
  Nat.ble (R + 2*U + 256*s) (3*v + 384*t + 3072*c + 43008*e + 430080*f) &&
  Nat.ble (R + 2*U + 262*s + 672) (3*v + 386*t + 3060*c + 42924*e + 429660*f) &&
  Nat.ble (5*V + 640*t + 14336*e + 184320*f) (L + 4*u + 512*s + 512*b) &&
  Nat.ble (5*V + 642*t + 14336*e + 184320*f + 448) (L + 4*u + 522*s + 508*b) &&
  Nat.ble (R + 4*U + 512*s + 256*b) (5*v + 640*t + 28672*e + 368640*f) &&
  Nat.ble (R + 4*U + 522*s + 256*b + 448) (5*v + 642*t + 28616*e + 368280*f) &&
  Nat.ble (6*V + 768*t + 192*a + 12288*e + 172032*f) (L + 8*u + 1024*s) &&
  Nat.ble (6*V + 770*t + 192*a + 12288*e + 172032*f + 384) (L + 8*u + 1036*s) &&
  Nat.ble (R + 8*U + 1024*s) (6*v + 768*t + 384*a + 24576*e + 344064*f) &&
  Nat.ble (R + 8*U + 1036*s + 384) (6*v + 770*t + 378*a + 24528*e + 343728*f) &&
  Nat.ble (9*V + 1152*t + 122880*f) (L + 8*u + 1024*s + 1536*b + 6144*c) &&
  Nat.ble (9*V + 1154*t + 122880*f + 504) (L + 8*u + 1042*s + 1524*b + 6120*c) &&
  Nat.ble (R + 8*U + 1024*s + 768*b + 3072*c) (9*v + 1152*t + 245760*f) &&
  Nat.ble (R + 8*U + 1042*s + 768*b + 3072*c + 504) (9*v + 1154*t + 245520*f) &&
  Nat.ble (10*V + 1280*t + 448*a + 114688*f) (L + 16*u + 2048*s + 4096*c) &&
  Nat.ble (10*V + 1282*t + 448*a + 114688*f + 336) (L + 16*u + 2068*s + 4080*c) &&
  Nat.ble (R + 16*U + 2048*s + 2048*c) (10*v + 1280*t + 896*a + 229376*f) &&
  Nat.ble (R + 16*U + 2068*s + 2048*c + 336) (10*v + 1282*t + 882*a + 229152*f) &&
  Nat.ble (12*V + 1536*t + 1344*a + 1536*b + 98304*f) (L + 32*u + 4096*s) &&
  Nat.ble (12*V + 1538*t + 1344*a + 1536*b + 98304*f + 528) (L + 32*u + 4120*s) &&
  Nat.ble (R + 32*U + 4096*s) (12*v + 1536*t + 2688*a + 3072*b + 196608*f) &&
  Nat.ble (R + 32*U + 4120*s + 528) (12*v + 1538*t + 2646*a + 3048*b + 196416*f) &&
  Nat.ble (17*V + 2176*t) (L + 16*u + 2048*s + 3584*b + 18432*c + 57344*e) &&
  Nat.ble (17*V + 2178*t + 1512) (L + 16*u + 2082*s + 3556*b + 18360*c + 57232*e) &&
  Nat.ble (R + 16*U + 2048*s + 1792*b + 9216*c + 28672*e) (17*v + 2176*t) &&
  Nat.ble (R + 16*U + 2082*s + 1792*b + 9216*c + 28672*e + 1512) (17*v + 2178*t) &&
  Nat.ble (18*V + 2304*t + 960*a) (L + 32*u + 4096*s + 12288*c + 49152*e) &&
  Nat.ble (18*V + 2306*t + 960*a + 1008) (L + 32*u + 4132*s + 12240*c + 49056*e) &&
  Nat.ble (R + 32*U + 4096*s + 6144*c + 24576*e) (18*v + 2304*t + 1920*a) &&
  Nat.ble (R + 32*U + 4132*s + 6144*c + 24576*e + 1008) (18*v + 2306*t + 1890*a) &&
  Nat.ble (20*V + 2560*t + 2880*a + 3584*b) (L + 64*u + 8192*s + 32768*e) &&
  Nat.ble (20*V + 2562*t + 2880*a + 3584*b + 1232) (L + 64*u + 8232*s + 32704*e) &&
  Nat.ble (R + 64*U + 8192*s + 16384*e) (20*v + 2560*t + 5760*a + 7168*b) &&
  Nat.ble (R + 64*U + 8232*s + 16384*e + 1232) (20*v + 2562*t + 5670*a + 7112*b) &&
  Nat.ble (24*V + 3072*t + 6720*a + 10752*b + 12288*c) (L + 128*u + 16384*s) &&
  Nat.ble (24*V + 3074*t + 6720*a + 10752*b + 12288*c + 3696) (L + 128*u + 16432*s) &&
  Nat.ble (R + 128*U + 16384*s) (24*v + 3072*t + 13440*a + 21504*b + 24576*c) &&
  Nat.ble (R + 128*U + 16432*s + 3696) (24*v + 3074*t + 13230*a + 21336*b + 24480*c)

/-- Endpoint inequalities for five active scales with scale 32 at the top. -/
def test32 (u U v V L R s t a b c e f : Nat) : Bool :=
  Nat.ble 16 (62*a) &&
  Nat.ble 140 (126*b) &&
  Nat.ble 194 (254*c) &&
  Nat.ble 72 (510*e) &&
  Nat.ble 2 (2046*f) &&
  Nat.ble (3*V + 384*t + 1536*c + 21504*e + 1904640*f) (L + 2*u + 256*s) &&
  Nat.ble (3*V + 386*t + 1536*c + 21504*e + 1904640*f + 3024) (L + 2*u + 262*s) &&
  Nat.ble (R + 2*U + 256*s) (3*v + 384*t + 3072*c + 43008*e + 3809280*f) &&
  Nat.ble (R + 2*U + 262*s + 3024) (3*v + 386*t + 3060*c + 42924*e + 3807420*f) &&
  Nat.ble (5*V + 640*t + 14336*e + 1777664*f) (L + 4*u + 512*s + 512*b) &&
  Nat.ble (5*V + 642*t + 14336*e + 1777664*f + 2016) (L + 4*u + 522*s + 508*b) &&
  Nat.ble (R + 4*U + 512*s + 256*b) (5*v + 640*t + 28672*e + 3555328*f) &&
  Nat.ble (R + 4*U + 522*s + 256*b + 2016) (5*v + 642*t + 28616*e + 3553592*f) &&
  Nat.ble (6*V + 768*t + 192*a + 12288*e + 1720320*f) (L + 8*u + 1024*s) &&
  Nat.ble (6*V + 770*t + 192*a + 12288*e + 1720320*f + 1728) (L + 8*u + 1036*s) &&
  Nat.ble (R + 8*U + 1024*s) (6*v + 768*t + 384*a + 24576*e + 3440640*f) &&
  Nat.ble (R + 8*U + 1036*s + 1728) (6*v + 770*t + 378*a + 24528*e + 3438960*f) &&
  Nat.ble (9*V + 1152*t + 1523712*f) (L + 8*u + 1024*s + 1536*b + 6144*c) &&
  Nat.ble (9*V + 1154*t + 1523712*f + 2328) (L + 8*u + 1042*s + 1524*b + 6120*c) &&
  Nat.ble (R + 8*U + 1024*s + 768*b + 3072*c) (9*v + 1152*t + 3047424*f) &&
  Nat.ble (R + 8*U + 1042*s + 768*b + 3072*c + 2328) (9*v + 1154*t + 3045936*f) &&
  Nat.ble (10*V + 1280*t + 448*a + 1474560*f) (L + 16*u + 2048*s + 4096*c) &&
  Nat.ble (10*V + 1282*t + 448*a + 1474560*f + 1552) (L + 16*u + 2068*s + 4080*c) &&
  Nat.ble (R + 16*U + 2048*s + 2048*c) (10*v + 1280*t + 896*a + 2949120*f) &&
  Nat.ble (R + 16*U + 2068*s + 2048*c + 1552) (10*v + 1282*t + 882*a + 2947680*f) &&
  Nat.ble (12*V + 1536*t + 1344*a + 1536*b + 1376256*f) (L + 32*u + 4096*s) &&
  Nat.ble (12*V + 1538*t + 1344*a + 1536*b + 1376256*f + 1680) (L + 32*u + 4120*s) &&
  Nat.ble (R + 32*U + 4096*s) (12*v + 1536*t + 2688*a + 3072*b + 2752512*f) &&
  Nat.ble (R + 32*U + 4120*s + 1680) (12*v + 1538*t + 2646*a + 3048*b + 2751168*f) &&
  Nat.ble (33*V + 4224*t) (L + 32*u + 4096*s + 7680*b + 43008*c + 172032*e) &&
  Nat.ble (33*V + 4226*t + 16296) (L + 32*u + 4162*s + 7620*b + 42840*c + 171696*e) &&
  Nat.ble (R + 32*U + 4096*s + 3840*b + 21504*c + 86016*e) (33*v + 4224*t) &&
  Nat.ble (R + 32*U + 4162*s + 3840*b + 21504*c + 86016*e + 16296) (33*v + 4226*t) &&
  Nat.ble (34*V + 4352*t + 1984*a) (L + 64*u + 8192*s + 28672*c + 147456*e) &&
  Nat.ble (34*V + 4354*t + 1984*a + 10864) (L + 64*u + 8260*s + 28560*c + 147168*e) &&
  Nat.ble (R + 64*U + 8192*s + 14336*c + 73728*e) (34*v + 4352*t + 3968*a) &&
  Nat.ble (R + 64*U + 8260*s + 14336*c + 73728*e + 10864) (34*v + 4354*t + 3906*a) &&
  Nat.ble (36*V + 4608*t + 5952*a + 7680*b) (L + 128*u + 16384*s + 98304*e) &&
  Nat.ble (36*V + 4610*t + 5952*a + 7680*b + 8400) (L + 128*u + 16456*s + 98112*e) &&
  Nat.ble (R + 128*U + 16384*s + 49152*e) (36*v + 4608*t + 11904*a + 15360*b) &&
  Nat.ble (R + 128*U + 16456*s + 49152*e + 8400) (36*v + 4610*t + 11718*a + 15240*b) &&
  Nat.ble (40*V + 5120*t + 13888*a + 23040*b + 28672*c) (L + 256*u + 32768*s) &&
  Nat.ble (40*V + 5122*t + 13888*a + 23040*b + 28672*c + 25200) (L + 256*u + 32848*s) &&
  Nat.ble (R + 256*U + 32768*s) (40*v + 5120*t + 27776*a + 46080*b + 57344*c) &&
  Nat.ble (R + 256*U + 32848*s + 25200) (40*v + 5122*t + 27342*a + 45720*b + 57120*c)

/-- Check one tile of the cover using only natural number arithmetic. -/
def tile (u U v V L R par res sign s t D a b c e f : Nat) : Bool :=
  Nat.ble (a+b+c+e+f) 8 && ((t+par)%2 == s%2) && ((t+sign*s)%3 == res) &&
    if e = 0 then
      (D == 16) && test4 u U v V L R s t a b c f
    else if D = 16 then
      test16 u U v V L R s t a b c e f
    else
      (D == 32) && test32 u U v V L R s t a b c e f

private theorem affine (x value corner slope offset : Int) (hx : 64 ≤ x)
    (atCorner : corner*x ≤ 128*value) (atInfinity : 0 ≤ corner+128*slope)
    (at64 : 0 ≤ corner+128*slope+2*offset) : 0 ≤ value+slope*x+offset := by
  have h1 := Int.mul_nonneg (by omega : 0 ≤ x-64) atInfinity
  have h2 : 0 ≤ 64*(corner+128*slope+2*offset) := by omega
  have he : (x-64)*(corner+128*slope)+64*(corner+128*slope+2*offset) =
      corner*x+128*(slope*x+offset) := by grind
  omega

private theorem lowerCorner (x l m h u V L P H : Int)
    (hp : 0 ≤ P) (hq : 0 ≤ H) (hl : u*x ≤ 128*l) (hm : 128*m ≤ V*x)
    (hh : L*x ≤ 128*h) :
    (2*L-2*H*V+2*P*u)*x ≤ 128*(2*h-2*H*m+2*P*l) := by
  have a := Int.mul_le_mul_of_nonneg_left hh (by decide : 0 ≤ (2:Int))
  have b := Int.mul_le_mul_of_nonneg_left hm (by omega : 0 ≤ 2*H)
  have c := Int.mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ 2*P)
  grind

private theorem upperCorner (x l m h U v R P H : Int)
    (hp : 0 ≤ P) (hq : 0 ≤ H) (hl : 128*l ≤ U*x) (hm : v*x ≤ 128*m)
    (hh : 128*h ≤ R*x) :
    (-2*R+2*H*v-2*P*U)*x ≤ 128*(-2*h+2*H*m-2*P*l) := by
  have a := Int.mul_le_mul_of_nonneg_left hh (by decide : 0 ≤ (2:Int))
  have b := Int.mul_le_mul_of_nonneg_left hm (by omega : 0 ≤ 2*H)
  have c := Int.mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ 2*P)
  grind

private theorem width (x r d w : Int) (hx : 64 ≤ x) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (check : 2*w ≤ (64*d-2)*r) : r*d*x+w ≤ 2*r*(d*x-1)-w := by
  have hp := Int.mul_nonneg (Int.mul_nonneg hr hd) (by omega : 0 ≤ x-64)
  grind

private theorem parity (x m h : Int) (s t par : Nat) (he : x % 2 = 0)
    (hp : (m-h)%2 = (par:Int)) (hc : (t+par)%2 = s%2) :
    ((m+x*t-s)-(h-t))%2 = 0 := by
  have hz : (x*(t:Int))%2 = 0 := by
    rw [Int.mul_emod, he]
    simp
  omega

private theorem residue (x l h : Int) (s t res sign : Nat) (hs : x%3 = (sign:Int))
    (hr : (h-l)%3 = (res:Int)) (hc : (t+sign*s)%3 = res) :
    ((l+x*s)-(h-t))%3 = 0 := by
  have hx : (x*(s:Int))%3 = ((sign:Int)*s)%3 := by
    have hs' : (sign:Int)%3 = sign := by omega
    rw [Int.mul_emod x, Int.mul_emod (sign:Int), hs, hs']
  have hz : ((t:Int)+(sign:Int)*s)%3 = res := by
    exact_mod_cast hc
  omega

private theorem test4_sound (u U v V L R s t a b c f : Nat)
    (ok : test4 u U v V L R s t a b c f = true) (x l m h : Int) (hx : 64 ≤ x)
    (hl : u*x ≤ 128*l) (hl' : 128*l ≤ U*x) (hm : v*x ≤ 128*m) (hm' : 128*m ≤ V*x)
    (hh : L*x ≤ 128*h) (hh' : 128*h ≤ R*x) :
    Facets4 (l+x*s) (m+x*t-s) (h-t)
      (a*1*x+56) (2*a*(1*x-1)-56) (b*2*x+90) (2*b*(2*x-1)-90) (c*4*x+35) (2*c*(4*x-1)-35)
      (f*16*x+1) (2*f*(16*x-1)-1) := by
  simp only [test4, Bool.and_eq_true_iff, Nat.ble_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w4⟩, w16⟩, c2_1li⟩, c2_1ls⟩, c2_1ui⟩,
    c2_1us⟩, c4_1li⟩, c4_1ls⟩, c4_1ui⟩, c4_1us⟩, c4_2li⟩, c4_2ls⟩, c4_2ui⟩, c4_2us⟩, c16_1li⟩,
    c16_1ls⟩, c16_1ui⟩, c16_1us⟩, c16_2li⟩, c16_2ls⟩, c16_2ui⟩, c16_2us⟩, c16_4li⟩, c16_4ls⟩,
    c16_4ui⟩, c16_4us⟩
  unfold Facets4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact width x a 1 56 hx (by omega) (by decide) (by omega)
  · exact width x b 2 90 hx (by omega) (by decide) (by omega)
  · exact width x c 4 35 hx (by omega) (by decide) (by omega)
  · exact width x f 16 1 hx (by omega) (by decide) (by omega)
  · have good := affine x (2*h - 6*m + 4*l) (2*L - 6*V + 4*u)
      (4*s - 6*t - 24*c - 3360*f) (6*s - 2*t - 420) hx
      (lowerCorner x l m h u V L 2 3 (by decide) (by decide) hl hm' hh)
      (by have := c2_1li; omega) (by have := c2_1ls; omega)
    grind
  · have good := affine x (-2*h + 6*m - 4*l) (-2*R + 6*v - 4*U)
      (-4*s + 6*t + 48*c + 6720*f) (-6*s + 2*t - 12*c - 420*f - 420) hx
      (upperCorner x l m h U v R 2 3 (by decide) (by decide) hl' hm hh')
      (by have := c2_1ui; omega) (by have := c2_1us; omega)
    grind
  · have good := affine x (2*h - 10*m + 8*l) (2*L - 10*V + 8*u)
      (8*s - 10*t + 8*b - 2880*f) (10*s - 2*t - 4*b - 360) hx
      (lowerCorner x l m h u V L 4 5 (by decide) (by decide) hl hm' hh)
      (by have := c4_1li; omega) (by have := c4_1ls; omega)
    grind
  · have good := affine x (-2*h + 10*m - 8*l) (-2*R + 10*v - 8*U)
      (-8*s + 10*t - 4*b + 5760*f) (-10*s + 2*t - 360*f - 360) hx
      (upperCorner x l m h U v R 4 5 (by decide) (by decide) hl' hm hh')
      (by have := c4_1ui; omega) (by have := c4_1us; omega)
    grind
  · have good := affine x (2*h - 12*m + 16*l) (2*L - 12*V + 16*u)
      (16*s - 12*t - 3*a - 2688*f) (12*s - 2*t - 336) hx
      (lowerCorner x l m h u V L 8 6 (by decide) (by decide) hl hm' hh)
      (by have := c4_2li; omega) (by have := c4_2ls; omega)
    grind
  · have good := affine x (-2*h + 12*m - 16*l) (-2*R + 12*v - 16*U)
      (-16*s + 12*t + 6*a + 5376*f) (-12*s + 2*t - 6*a - 336*f - 336) hx
      (upperCorner x l m h U v R 8 6 (by decide) (by decide) hl' hm hh')
      (by have := c4_2ui; omega) (by have := c4_2us; omega)
    grind
  · have good := affine x (2*h - 34*m + 32*l) (2*L - 34*V + 32*u)
      (32*s - 34*t + 56*b + 288*c) (34*s - 2*t - 28*b - 72*c - 2520) hx
      (lowerCorner x l m h u V L 16 17 (by decide) (by decide) hl hm' hh)
      (by have := c16_1li; omega) (by have := c16_1ls; omega)
    grind
  · have good := affine x (-2*h + 34*m - 32*l) (-2*R + 34*v - 32*U)
      (-32*s + 34*t - 28*b - 144*c) (-34*s + 2*t - 2520) hx
      (upperCorner x l m h U v R 16 17 (by decide) (by decide) hl' hm hh')
      (by have := c16_1ui; omega) (by have := c16_1us; omega)
    grind
  · have good := affine x (2*h - 36*m + 64*l) (2*L - 36*V + 64*u)
      (64*s - 36*t - 15*a + 192*c) (36*s - 2*t - 48*c - 1680) hx
      (lowerCorner x l m h u V L 32 18 (by decide) (by decide) hl hm' hh)
      (by have := c16_2li; omega) (by have := c16_2ls; omega)
    grind
  · have good := affine x (-2*h + 36*m - 64*l) (-2*R + 36*v - 64*U)
      (-64*s + 36*t + 30*a - 96*c) (-36*s + 2*t - 30*a - 1680) hx
      (upperCorner x l m h U v R 32 18 (by decide) (by decide) hl' hm hh')
      (by have := c16_2ui; omega) (by have := c16_2us; omega)
    grind
  · have good := affine x (2*h - 40*m + 128*l) (2*L - 40*V + 128*u)
      (128*s - 40*t - 45*a - 56*b) (40*s - 2*t - 5040) hx
      (lowerCorner x l m h u V L 64 20 (by decide) (by decide) hl hm' hh)
      (by have := c16_4li; omega) (by have := c16_4ls; omega)
    grind
  · have good := affine x (-2*h + 40*m - 128*l) (-2*R + 40*v - 128*U)
      (-128*s + 40*t + 90*a + 112*b) (-40*s + 2*t - 90*a - 56*b - 5040) hx
      (upperCorner x l m h U v R 64 20 (by decide) (by decide) hl' hm hh')
      (by have := c16_4ui; omega) (by have := c16_4us; omega)
    grind

private theorem test16_sound (u U v V L R s t a b c e f : Nat)
    (ok : test16 u U v V L R s t a b c e f = true) (x l m h : Int) (hx : 64 ≤ x)
    (hl : u*x ≤ 128*l) (hl' : 128*l ≤ U*x) (hm : v*x ≤ 128*m) (hm' : 128*m ≤ V*x)
    (hh : L*x ≤ 128*h) (hh' : 128*h ≤ R*x) :
    Facets16 (l+x*s) (m+x*t-s) (h-t)
      (a*1*x+8) (2*a*(1*x-1)-8) (b*2*x+22) (2*b*(2*x-1)-22) (c*4*x+21) (2*c*(4*x-1)-21) (e*8*x+8)
      (2*e*(8*x-1)-8) (f*16*x+1) (2*f*(16*x-1)-1) := by
  simp only [test16, Bool.and_eq_true_iff, Nat.ble_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w4⟩, w8⟩, w16⟩, c2_1li⟩,
    c2_1ls⟩, c2_1ui⟩, c2_1us⟩, c4_1li⟩, c4_1ls⟩, c4_1ui⟩, c4_1us⟩, c4_2li⟩, c4_2ls⟩, c4_2ui⟩,
    c4_2us⟩, c8_1li⟩, c8_1ls⟩, c8_1ui⟩, c8_1us⟩, c8_2li⟩, c8_2ls⟩, c8_2ui⟩, c8_2us⟩, c8_4li⟩,
    c8_4ls⟩, c8_4ui⟩, c8_4us⟩, c16_1li⟩, c16_1ls⟩, c16_1ui⟩, c16_1us⟩, c16_2li⟩, c16_2ls⟩,
    c16_2ui⟩, c16_2us⟩, c16_4li⟩, c16_4ls⟩, c16_4ui⟩, c16_4us⟩, c16_8li⟩, c16_8ls⟩, c16_8ui⟩,
    c16_8us⟩
  unfold Facets16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact width x a 1 8 hx (by omega) (by decide) (by omega)
  · exact width x b 2 22 hx (by omega) (by decide) (by omega)
  · exact width x c 4 21 hx (by omega) (by decide) (by omega)
  · exact width x e 8 8 hx (by omega) (by decide) (by omega)
  · exact width x f 16 1 hx (by omega) (by decide) (by omega)
  · have good := affine x (2*h - 6*m + 4*l) (2*L - 6*V + 4*u)
      (4*s - 6*t - 24*c - 336*e - 3360*f) (6*s - 2*t - 672) hx
      (lowerCorner x l m h u V L 2 3 (by decide) (by decide) hl hm' hh)
      (by have := c2_1li; omega) (by have := c2_1ls; omega)
    grind
  · have good := affine x (-2*h + 6*m - 4*l) (-2*R + 6*v - 4*U)
      (-4*s + 6*t + 48*c + 672*e + 6720*f) (-6*s + 2*t - 12*c - 84*e - 420*f - 672) hx
      (upperCorner x l m h U v R 2 3 (by decide) (by decide) hl' hm hh')
      (by have := c2_1ui; omega) (by have := c2_1us; omega)
    grind
  · have good := affine x (2*h - 10*m + 8*l) (2*L - 10*V + 8*u)
      (8*s - 10*t + 8*b - 224*e - 2880*f) (10*s - 2*t - 4*b - 448) hx
      (lowerCorner x l m h u V L 4 5 (by decide) (by decide) hl hm' hh)
      (by have := c4_1li; omega) (by have := c4_1ls; omega)
    grind
  · have good := affine x (-2*h + 10*m - 8*l) (-2*R + 10*v - 8*U)
      (-8*s + 10*t - 4*b + 448*e + 5760*f) (-10*s + 2*t - 56*e - 360*f - 448) hx
      (upperCorner x l m h U v R 4 5 (by decide) (by decide) hl' hm hh')
      (by have := c4_1ui; omega) (by have := c4_1us; omega)
    grind
  · have good := affine x (2*h - 12*m + 16*l) (2*L - 12*V + 16*u)
      (16*s - 12*t - 3*a - 192*e - 2688*f) (12*s - 2*t - 384) hx
      (lowerCorner x l m h u V L 8 6 (by decide) (by decide) hl hm' hh)
      (by have := c4_2li; omega) (by have := c4_2ls; omega)
    grind
  · have good := affine x (-2*h + 12*m - 16*l) (-2*R + 12*v - 16*U)
      (-16*s + 12*t + 6*a + 384*e + 5376*f) (-12*s + 2*t - 6*a - 48*e - 336*f - 384) hx
      (upperCorner x l m h U v R 8 6 (by decide) (by decide) hl' hm hh')
      (by have := c4_2ui; omega) (by have := c4_2us; omega)
    grind
  · have good := affine x (2*h - 18*m + 16*l) (2*L - 18*V + 16*u)
      (16*s - 18*t + 24*b + 96*c - 1920*f) (18*s - 2*t - 12*b - 24*c - 504) hx
      (lowerCorner x l m h u V L 8 9 (by decide) (by decide) hl hm' hh)
      (by have := c8_1li; omega) (by have := c8_1ls; omega)
    grind
  · have good := affine x (-2*h + 18*m - 16*l) (-2*R + 18*v - 16*U)
      (-16*s + 18*t - 12*b - 48*c + 3840*f) (-18*s + 2*t - 240*f - 504) hx
      (upperCorner x l m h U v R 8 9 (by decide) (by decide) hl' hm hh')
      (by have := c8_1ui; omega) (by have := c8_1us; omega)
    grind
  · have good := affine x (2*h - 20*m + 32*l) (2*L - 20*V + 32*u)
      (32*s - 20*t - 7*a + 64*c - 1792*f) (20*s - 2*t - 16*c - 336) hx
      (lowerCorner x l m h u V L 16 10 (by decide) (by decide) hl hm' hh)
      (by have := c8_2li; omega) (by have := c8_2ls; omega)
    grind
  · have good := affine x (-2*h + 20*m - 32*l) (-2*R + 20*v - 32*U)
      (-32*s + 20*t + 14*a - 32*c + 3584*f) (-20*s + 2*t - 14*a - 224*f - 336) hx
      (upperCorner x l m h U v R 16 10 (by decide) (by decide) hl' hm hh')
      (by have := c8_2ui; omega) (by have := c8_2us; omega)
    grind
  · have good := affine x (2*h - 24*m + 64*l) (2*L - 24*V + 64*u)
      (64*s - 24*t - 21*a - 24*b - 1536*f) (24*s - 2*t - 528) hx
      (lowerCorner x l m h u V L 32 12 (by decide) (by decide) hl hm' hh)
      (by have := c8_4li; omega) (by have := c8_4ls; omega)
    grind
  · have good := affine x (-2*h + 24*m - 64*l) (-2*R + 24*v - 64*U)
      (-64*s + 24*t + 42*a + 48*b + 3072*f) (-24*s + 2*t - 42*a - 24*b - 192*f - 528) hx
      (upperCorner x l m h U v R 32 12 (by decide) (by decide) hl' hm hh')
      (by have := c8_4ui; omega) (by have := c8_4us; omega)
    grind
  · have good := affine x (2*h - 34*m + 32*l) (2*L - 34*V + 32*u)
      (32*s - 34*t + 56*b + 288*c + 896*e) (34*s - 2*t - 28*b - 72*c - 112*e - 1512) hx
      (lowerCorner x l m h u V L 16 17 (by decide) (by decide) hl hm' hh)
      (by have := c16_1li; omega) (by have := c16_1ls; omega)
    grind
  · have good := affine x (-2*h + 34*m - 32*l) (-2*R + 34*v - 32*U)
      (-32*s + 34*t - 28*b - 144*c - 448*e) (-34*s + 2*t - 1512) hx
      (upperCorner x l m h U v R 16 17 (by decide) (by decide) hl' hm hh')
      (by have := c16_1ui; omega) (by have := c16_1us; omega)
    grind
  · have good := affine x (2*h - 36*m + 64*l) (2*L - 36*V + 64*u)
      (64*s - 36*t - 15*a + 192*c + 768*e) (36*s - 2*t - 48*c - 96*e - 1008) hx
      (lowerCorner x l m h u V L 32 18 (by decide) (by decide) hl hm' hh)
      (by have := c16_2li; omega) (by have := c16_2ls; omega)
    grind
  · have good := affine x (-2*h + 36*m - 64*l) (-2*R + 36*v - 64*U)
      (-64*s + 36*t + 30*a - 96*c - 384*e) (-36*s + 2*t - 30*a - 1008) hx
      (upperCorner x l m h U v R 32 18 (by decide) (by decide) hl' hm hh')
      (by have := c16_2ui; omega) (by have := c16_2us; omega)
    grind
  · have good := affine x (2*h - 40*m + 128*l) (2*L - 40*V + 128*u)
      (128*s - 40*t - 45*a - 56*b + 512*e) (40*s - 2*t - 64*e - 1232) hx
      (lowerCorner x l m h u V L 64 20 (by decide) (by decide) hl hm' hh)
      (by have := c16_4li; omega) (by have := c16_4ls; omega)
    grind
  · have good := affine x (-2*h + 40*m - 128*l) (-2*R + 40*v - 128*U)
      (-128*s + 40*t + 90*a + 112*b - 256*e) (-40*s + 2*t - 90*a - 56*b - 1232) hx
      (upperCorner x l m h U v R 64 20 (by decide) (by decide) hl' hm hh')
      (by have := c16_4ui; omega) (by have := c16_4us; omega)
    grind
  · have good := affine x (2*h - 48*m + 256*l) (2*L - 48*V + 256*u)
      (256*s - 48*t - 105*a - 168*b - 192*c) (48*s - 2*t - 3696) hx
      (lowerCorner x l m h u V L 128 24 (by decide) (by decide) hl hm' hh)
      (by have := c16_8li; omega) (by have := c16_8ls; omega)
    grind
  · have good := affine x (-2*h + 48*m - 256*l) (-2*R + 48*v - 256*U)
      (-256*s + 48*t + 210*a + 336*b + 384*c) (-48*s + 2*t - 210*a - 168*b - 96*c - 3696) hx
      (upperCorner x l m h U v R 128 24 (by decide) (by decide) hl' hm hh')
      (by have := c16_8ui; omega) (by have := c16_8us; omega)
    grind

private theorem test32_sound (u U v V L R s t a b c e f : Nat)
    (ok : test32 u U v V L R s t a b c e f = true) (x l m h : Int) (hx : 64 ≤ x)
    (hl : u*x ≤ 128*l) (hl' : 128*l ≤ U*x) (hm : v*x ≤ 128*m) (hm' : 128*m ≤ V*x)
    (hh : L*x ≤ 128*h) (hh' : 128*h ≤ R*x) :
    Facets32 (l+x*s) (m+x*t-s) (h-t)
      (a*1*x+8) (2*a*(1*x-1)-8) (b*2*x+70) (2*b*(2*x-1)-70) (c*4*x+97) (2*c*(4*x-1)-97) (e*8*x+36)
      (2*e*(8*x-1)-36) (f*32*x+1) (2*f*(32*x-1)-1) := by
  simp only [test32, Bool.and_eq_true_iff, Nat.ble_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w4⟩, w8⟩, w32⟩, c2_1li⟩,
    c2_1ls⟩, c2_1ui⟩, c2_1us⟩, c4_1li⟩, c4_1ls⟩, c4_1ui⟩, c4_1us⟩, c4_2li⟩, c4_2ls⟩, c4_2ui⟩,
    c4_2us⟩, c8_1li⟩, c8_1ls⟩, c8_1ui⟩, c8_1us⟩, c8_2li⟩, c8_2ls⟩, c8_2ui⟩, c8_2us⟩, c8_4li⟩,
    c8_4ls⟩, c8_4ui⟩, c8_4us⟩, c32_1li⟩, c32_1ls⟩, c32_1ui⟩, c32_1us⟩, c32_2li⟩, c32_2ls⟩,
    c32_2ui⟩, c32_2us⟩, c32_4li⟩, c32_4ls⟩, c32_4ui⟩, c32_4us⟩, c32_8li⟩, c32_8ls⟩, c32_8ui⟩,
    c32_8us⟩
  unfold Facets32
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact width x a 1 8 hx (by omega) (by decide) (by omega)
  · exact width x b 2 70 hx (by omega) (by decide) (by omega)
  · exact width x c 4 97 hx (by omega) (by decide) (by omega)
  · exact width x e 8 36 hx (by omega) (by decide) (by omega)
  · exact width x f 32 1 hx (by omega) (by decide) (by omega)
  · have good := affine x (2*h - 6*m + 4*l) (2*L - 6*V + 4*u)
      (4*s - 6*t - 24*c - 336*e - 29760*f) (6*s - 2*t - 3024) hx
      (lowerCorner x l m h u V L 2 3 (by decide) (by decide) hl hm' hh)
      (by have := c2_1li; omega) (by have := c2_1ls; omega)
    grind
  · have good := affine x (-2*h + 6*m - 4*l) (-2*R + 6*v - 4*U)
      (-4*s + 6*t + 48*c + 672*e + 59520*f) (-6*s + 2*t - 12*c - 84*e - 1860*f - 3024) hx
      (upperCorner x l m h U v R 2 3 (by decide) (by decide) hl' hm hh')
      (by have := c2_1ui; omega) (by have := c2_1us; omega)
    grind
  · have good := affine x (2*h - 10*m + 8*l) (2*L - 10*V + 8*u)
      (8*s - 10*t + 8*b - 224*e - 27776*f) (10*s - 2*t - 4*b - 2016) hx
      (lowerCorner x l m h u V L 4 5 (by decide) (by decide) hl hm' hh)
      (by have := c4_1li; omega) (by have := c4_1ls; omega)
    grind
  · have good := affine x (-2*h + 10*m - 8*l) (-2*R + 10*v - 8*U)
      (-8*s + 10*t - 4*b + 448*e + 55552*f) (-10*s + 2*t - 56*e - 1736*f - 2016) hx
      (upperCorner x l m h U v R 4 5 (by decide) (by decide) hl' hm hh')
      (by have := c4_1ui; omega) (by have := c4_1us; omega)
    grind
  · have good := affine x (2*h - 12*m + 16*l) (2*L - 12*V + 16*u)
      (16*s - 12*t - 3*a - 192*e - 26880*f) (12*s - 2*t - 1728) hx
      (lowerCorner x l m h u V L 8 6 (by decide) (by decide) hl hm' hh)
      (by have := c4_2li; omega) (by have := c4_2ls; omega)
    grind
  · have good := affine x (-2*h + 12*m - 16*l) (-2*R + 12*v - 16*U)
      (-16*s + 12*t + 6*a + 384*e + 53760*f) (-12*s + 2*t - 6*a - 48*e - 1680*f - 1728) hx
      (upperCorner x l m h U v R 8 6 (by decide) (by decide) hl' hm hh')
      (by have := c4_2ui; omega) (by have := c4_2us; omega)
    grind
  · have good := affine x (2*h - 18*m + 16*l) (2*L - 18*V + 16*u)
      (16*s - 18*t + 24*b + 96*c - 23808*f) (18*s - 2*t - 12*b - 24*c - 2328) hx
      (lowerCorner x l m h u V L 8 9 (by decide) (by decide) hl hm' hh)
      (by have := c8_1li; omega) (by have := c8_1ls; omega)
    grind
  · have good := affine x (-2*h + 18*m - 16*l) (-2*R + 18*v - 16*U)
      (-16*s + 18*t - 12*b - 48*c + 47616*f) (-18*s + 2*t - 1488*f - 2328) hx
      (upperCorner x l m h U v R 8 9 (by decide) (by decide) hl' hm hh')
      (by have := c8_1ui; omega) (by have := c8_1us; omega)
    grind
  · have good := affine x (2*h - 20*m + 32*l) (2*L - 20*V + 32*u)
      (32*s - 20*t - 7*a + 64*c - 23040*f) (20*s - 2*t - 16*c - 1552) hx
      (lowerCorner x l m h u V L 16 10 (by decide) (by decide) hl hm' hh)
      (by have := c8_2li; omega) (by have := c8_2ls; omega)
    grind
  · have good := affine x (-2*h + 20*m - 32*l) (-2*R + 20*v - 32*U)
      (-32*s + 20*t + 14*a - 32*c + 46080*f) (-20*s + 2*t - 14*a - 1440*f - 1552) hx
      (upperCorner x l m h U v R 16 10 (by decide) (by decide) hl' hm hh')
      (by have := c8_2ui; omega) (by have := c8_2us; omega)
    grind
  · have good := affine x (2*h - 24*m + 64*l) (2*L - 24*V + 64*u)
      (64*s - 24*t - 21*a - 24*b - 21504*f) (24*s - 2*t - 1680) hx
      (lowerCorner x l m h u V L 32 12 (by decide) (by decide) hl hm' hh)
      (by have := c8_4li; omega) (by have := c8_4ls; omega)
    grind
  · have good := affine x (-2*h + 24*m - 64*l) (-2*R + 24*v - 64*U)
      (-64*s + 24*t + 42*a + 48*b + 43008*f) (-24*s + 2*t - 42*a - 24*b - 1344*f - 1680) hx
      (upperCorner x l m h U v R 32 12 (by decide) (by decide) hl' hm hh')
      (by have := c8_4ui; omega) (by have := c8_4us; omega)
    grind
  · have good := affine x (2*h - 66*m + 64*l) (2*L - 66*V + 64*u)
      (64*s - 66*t + 120*b + 672*c + 2688*e) (66*s - 2*t - 60*b - 168*c - 336*e - 16296) hx
      (lowerCorner x l m h u V L 32 33 (by decide) (by decide) hl hm' hh)
      (by have := c32_1li; omega) (by have := c32_1ls; omega)
    grind
  · have good := affine x (-2*h + 66*m - 64*l) (-2*R + 66*v - 64*U)
      (-64*s + 66*t - 60*b - 336*c - 1344*e) (-66*s + 2*t - 16296) hx
      (upperCorner x l m h U v R 32 33 (by decide) (by decide) hl' hm hh')
      (by have := c32_1ui; omega) (by have := c32_1us; omega)
    grind
  · have good := affine x (2*h - 68*m + 128*l) (2*L - 68*V + 128*u)
      (128*s - 68*t - 31*a + 448*c + 2304*e) (68*s - 2*t - 112*c - 288*e - 10864) hx
      (lowerCorner x l m h u V L 64 34 (by decide) (by decide) hl hm' hh)
      (by have := c32_2li; omega) (by have := c32_2ls; omega)
    grind
  · have good := affine x (-2*h + 68*m - 128*l) (-2*R + 68*v - 128*U)
      (-128*s + 68*t + 62*a - 224*c - 1152*e) (-68*s + 2*t - 62*a - 10864) hx
      (upperCorner x l m h U v R 64 34 (by decide) (by decide) hl' hm hh')
      (by have := c32_2ui; omega) (by have := c32_2us; omega)
    grind
  · have good := affine x (2*h - 72*m + 256*l) (2*L - 72*V + 256*u)
      (256*s - 72*t - 93*a - 120*b + 1536*e) (72*s - 2*t - 192*e - 8400) hx
      (lowerCorner x l m h u V L 128 36 (by decide) (by decide) hl hm' hh)
      (by have := c32_4li; omega) (by have := c32_4ls; omega)
    grind
  · have good := affine x (-2*h + 72*m - 256*l) (-2*R + 72*v - 256*U)
      (-256*s + 72*t + 186*a + 240*b - 768*e) (-72*s + 2*t - 186*a - 120*b - 8400) hx
      (upperCorner x l m h U v R 128 36 (by decide) (by decide) hl' hm hh')
      (by have := c32_4ui; omega) (by have := c32_4us; omega)
    grind
  · have good := affine x (2*h - 80*m + 512*l) (2*L - 80*V + 512*u)
      (512*s - 80*t - 217*a - 360*b - 448*c) (80*s - 2*t - 25200) hx
      (lowerCorner x l m h u V L 256 40 (by decide) (by decide) hl hm' hh)
      (by have := c32_8li; omega) (by have := c32_8ls; omega)
    grind
  · have good := affine x (-2*h + 80*m - 512*l) (-2*R + 80*v - 512*U)
      (-512*s + 80*t + 434*a + 720*b + 896*c) (-80*s + 2*t - 434*a - 360*b - 224*c - 25200) hx
      (upperCorner x l m h U v R 256 40 (by decide) (by decide) hl' hm hh')
      (by have := c32_8ui; omega) (by have := c32_8us; omega)
    grind

/-- Any point in an accepted tile has integer block sums with at most eight blocks. -/
theorem tile_sound (u U v V L R par res sign s t D a b c e f : Nat)
    (ok : tile u U v V L R par res sign s t D a b c e f = true)
    (x l m h : Int) (hx : 64 ≤ x) (he : x % 2 = 0) (hs : x % 3 = (sign:Int))
    (hp : (m-h)%2 = (par:Int)) (hr : (h-l)%3 = (res:Int))
    (hl : u*x ≤ 128*l) (hl' : 128*l ≤ U*x) (hm : v*x ≤ 128*m) (hm' : 128*m ≤ V*x)
    (hh : L*x ≤ 128*h) (hh' : 128*h ≤ R*x) :
    ∃ s t : Int, Moments x (l+x*s) (m+x*t-s) (h-t) := by
  simp only [tile, Bool.and_eq_true_iff, Nat.ble_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨count, cp⟩, cr⟩, tests⟩ := ok
  have hpar := parity x m h s t par he hp cp
  have hres := residue x l h s t res sign hs hr cr
  refine ⟨s, t, ?_⟩
  by_cases empty : e = 0
  · simp only [empty, ite_true, Bool.and_eq_true_iff, beq_iff_eq] at tests
    exact round4 x (l+x*s) (m+x*t-s) (h-t) a b c f
      (by omega) (by omega) (by omega) (by omega) (by omega) hpar hres
      (test4_sound u U v V L R s t a b c f tests.2 x l m h hx hl hl' hm hm' hh hh')
  · simp only [ite_eq_right empty] at tests
    by_cases d16 : D = 16
    · simp only [ite_eq_left d16] at tests
      exact round16 x (l+x*s) (m+x*t-s) (h-t) a b c e f
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hpar hres
        (test16_sound u U v V L R s t a b c e f tests x l m h hx hl hl' hm hm' hh hh')
    · simp only [ite_eq_right d16, Bool.and_eq_true_iff, beq_iff_eq] at tests
      exact round32 x (l+x*s) (m+x*t-s) (h-t) a b c e f
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hpar hres
        (test32_sound u U v V L R s t a b c e f tests.2 x l m h hx hl hl' hm hm' hh hh')

#print axioms tile_sound

end Cubes
