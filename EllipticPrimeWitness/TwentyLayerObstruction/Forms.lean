import Chain
/- Exact division-polynomial factorization and integral Bezout identity. -/
noncomputable section
namespace Family.Split
open WeierstrassCurve Family.Balance
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]

def g (x z : R) :=
    (256) * x^0 * z^12 +
    (1024) * x^3 * z^9 +
    (1536) * x^6 * z^6 +
    (52) * x^9 * z^3 +
    (13) * x^12 * z^0

def h (x z : R) :=
    (281474976710656) * x^0 * z^72 +
    (-24910535438893056) * x^3 * z^69 +
    (-303412432708042752) * x^6 * z^66 +
    (406467458556231680) * x^9 * z^63 +
    (-6887799332737646592) * x^12 * z^60 +
    (-25187330344360083456) * x^15 * z^57 +
    (-28452525217635368960) * x^18 * z^54 +
    (-10852351753819521024) * x^21 * z^51 +
    (15446902871370498048) * x^24 * z^48 +
    (46298155061690236928) * x^27 * z^45 +
    (57973335878862372864) * x^30 * z^42 +
    (35813418871969284096) * x^33 * z^39 +
    (9776627699886850048) * x^36 * z^36 +
    (1191680676760387584) * x^39 * z^33 +
    (472828897168195584) * x^42 * z^30 +
    (344380478553325568) * x^45 * z^27 +
    (121029686398550016) * x^48 * z^24 +
    (6610532017029120) * x^51 * z^21 +
    (-1077702546747392) * x^54 * z^18 +
    (-23075597005824) * x^57 * z^15 +
    (175466992128) * x^60 * z^12 +
    (-7138425088) * x^63 * z^9 +
    (-12775008) * x^66 * z^6 +
    (22992) * x^69 * z^3 +
    (1) * x^72 * z^0

def u (x z : R) :=
    (11161688357200451298480130531262464) * x^0 * z^69 +
    (-48082943547494512764237390423261184) * x^3 * z^66 +
    (73657958499286428252880459565891584) * x^6 * z^63 +
    (-56510834062721004548068154066075648) * x^9 * z^60 +
    (-1045985474000942845073718129228513280) * x^12 * z^57 +
    (-1454189912750310705166431559004192768) * x^15 * z^54 +
    (-769255096621884150313902241216462848) * x^18 * z^51 +
    (284720793354314421739388762006224896) * x^21 * z^48 +
    (1852640706502220136320879955101614080) * x^24 * z^45 +
    (2845684195152210318275580070788595712) * x^27 * z^42 +
    (1944834247749606056634103277031522304) * x^30 * z^39 +
    (554119494961386432828680357179031552) * x^33 * z^36 +
    (62828300604477811463467089363206144) * x^36 * z^33 +
    (22422832582555673150325190052282368) * x^39 * z^30 +
    (18275727304583596624662988434440192) * x^42 * z^27 +
    (6974274667415371506336693171781632) * x^45 * z^24 +
    (403058733102106773470126760984576) * x^48 * z^21 +
    (-62656659993011170780234704629760) * x^51 * z^18 +
    (-1351888844782725650996682152960) * x^54 * z^15 +
    (10368941910048879355195333376) * x^57 * z^12 +
    (-417174672867812484071896832) * x^60 * z^9 +
    (-747285328739648312897552) * x^63 * z^6 +
    (1344285956077969451420) * x^66 * z^3 +
    (58468220436027895) * x^69 * z^0

def v (x z : R) :=
    (-36318761779025002432) * x^0 * z^9 +
    (-89013710208205759104) * x^3 * z^6 +
    (-2840561029282615080) * x^6 * z^3 +
    (-760086865668362635) * x^9 * z^0

lemma bezout (x z : R) :
    u x z * g x z + v x z * h x z = 2^54 * 3^40 * 13 * z^81 := by
  unfold u v g h
  ring

lemma factor_eval (x : ℚ) : (Layer.f ℚ).eval x = g x 1 * h x 1 := by
  rw [Layer.f, Balance.u_eq, Balance.reducedEDS]
  have O := preNormEDS'_odd ((Balance.sq x)^2) (3*x^4 + 12*x) (2*(x^6 + 20*x^3 - 8))
  have E := preNormEDS'_even ((Balance.sq x)^2) (3*x^4 + 12*x) (2*(x^6 + 20*x^3 - 8))
  have h13 := O 4
  have h8 := E 1
  have h7 := O 1
  have h6 := E 0
  have h5 := O 0
  norm_num [show Even 4 by decide, show ¬ Even 1 by decide] at h13 h8 h7 h6 h5
  rw [h13, h8, h7, h6, h5]
  unfold g h Balance.sq
  ring

lemma scaleG {K : Type} [Field K] (x z : K) (hz : z ≠ 0) :
    g (x/z) 1 * z^12 = g x z := by
  unfold g
  field_simp

lemma castG (x z : ℤ) : ((g x z : ℤ) : R) = g (x:R) (z:R) := by
  unfold g
  push_cast
  rfl

lemma scaleH {K : Type} [Field K] (x z : K) (hz : z ≠ 0) :
    h (x/z) 1 * z^72 = h x z := by
  unfold h
  field_simp

lemma castH (x z : ℤ) : ((h x z : ℤ) : R) = h (x:R) (z:R) := by
  unfold h
  push_cast
  rfl

def G (n : ℕ) := g (xNum n) (xDen n)
def H (n : ℕ) := h (xNum n) (xDen n)

theorem factor {n : ℕ} (hn : 0 < n) : Layer.A n = G n * H n := by
  have hb := nontorsion n hn
  apply Int.cast_injective (α:=ℚ)
  rw [Layer.A_eval hb, factor_eval, G,H,Int.cast_mul,castG,castH,cast_num,cast_den,
      ←scaleG _ _ hb,←scaleH _ _ hb,T]
  ring

#print axioms bezout
#print axioms factor
end Family.Split

