-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Remarks
public import RadiativeBounds.Transport.SlabPoincare

/-!
# Vacuum octants that touch only at isolated points

Two vacuum octants of the unit slab, one at each face, whose closures touch only at isolated points.
The harmonic depth is `0`, but the homogenized resistance is positive. The potential is
`a / (a + b)`, where `a` and `b` behave like the squared distances to the two octants. Its gradient
is at most `C / r` at the contact points, and `r⁻²` is integrable in three dimensions. It is the
limit of the `C¹` potentials `a / (a + b + ε (1 - z)²)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-! ### The square of the positive part -/

/-- The square of the positive part, a `C¹` function. -/
private def sqPos (x : ℝ) : ℝ := max x 0 ^ 2

private lemma sqPos_nonneg (x : ℝ) : 0 ≤ sqPos x := sq_nonneg _

private lemma sqPos_of_nonpos {x : ℝ} (hx : x ≤ 0) : sqPos x = 0 := by
  simp [sqPos, max_eq_right hx]

private lemma sqPos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sqPos x = x ^ 2 := by
  simp [sqPos, max_eq_left hx]

private lemma sqPos_neg_add (x : ℝ) : sqPos (-x) + sqPos x = x ^ 2 := by
  rcases le_total x 0 with h | h
  · rw [sqPos_of_nonneg (by linarith), sqPos_of_nonpos h]
    ring
  · rw [sqPos_of_nonneg h, sqPos_of_nonpos (by linarith)]
    ring

private lemma sqPos_hasDerivAt (x : ℝ) : HasDerivAt sqPos (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : sqPos =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact sqPos_of_nonpos (le_of_lt hy)
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h1
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
    have h1 := sqPos_neg_add y
    have h2 := sqPos_nonneg y
    have h3 := sqPos_nonneg (-y)
    rw [zero_add, sqPos_of_nonpos le_rfl, smul_zero, sub_zero, sub_zero, one_mul,
      Real.norm_of_nonneg h2, Real.norm_of_nonneg (sq_nonneg y)]
    linarith
  · have h1 : sqPos =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact sqPos_of_nonneg (le_of_lt hy)
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq h1

private lemma sqPos_contDiff : ContDiff ℝ 1 sqPos := by
  refine contDiff_one_iff_deriv.2 ⟨fun x => (sqPos_hasDerivAt x).differentiableAt, ?_⟩
  have h : deriv sqPos = fun x => 2 * max x 0 := funext fun x => (sqPos_hasDerivAt x).deriv
  rw [h]
  fun_prop

private lemma sqPos_sin_hasDerivAt (σ x : ℝ) :
    HasDerivAt (fun x => sqPos (-σ * Real.sin (2 * Real.pi * x)))
      (2 * max (-σ * Real.sin (2 * Real.pi * x)) 0 *
        (-σ * (Real.cos (2 * Real.pi * x) * (2 * Real.pi)))) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  exact (sqPos_hasDerivAt _).comp x (h1.sin.const_mul (-σ))

/-! ### The squared distances to the octants -/

/-- For `σ = 1` a `C¹` function that vanishes exactly on the lower octant and on `z = 0`; for
`σ = -1` the same for the upper octant and `z = 1`. The number `ε` lifts it away from the face. -/
private def octCone (σ ε : ℝ) (p : SlabPos) : ℝ :=
  (1 / 2 + σ * (p.2 - 1 / 2)) ^ 2 * (sqPos (-σ * Real.sin (2 * Real.pi * p.1.1)) +
    sqPos (-σ * Real.sin (2 * Real.pi * p.1.2)) + ε) + sqPos (σ * (p.2 - 1 / 2))

/-- The three partial derivatives of `octCone`. -/
private def octConeD (σ ε : ℝ) (p : SlabPos) : Fin 3 → ℝ :=
  ![(1 / 2 + σ * (p.2 - 1 / 2)) ^ 2 * (2 * max (-σ * Real.sin (2 * Real.pi * p.1.1)) 0 *
      (-σ * (Real.cos (2 * Real.pi * p.1.1) * (2 * Real.pi)))),
    (1 / 2 + σ * (p.2 - 1 / 2)) ^ 2 * (2 * max (-σ * Real.sin (2 * Real.pi * p.1.2)) 0 *
      (-σ * (Real.cos (2 * Real.pi * p.1.2) * (2 * Real.pi)))),
    2 * (1 / 2 + σ * (p.2 - 1 / 2)) * σ * (sqPos (-σ * Real.sin (2 * Real.pi * p.1.1)) +
      sqPos (-σ * Real.sin (2 * Real.pi * p.1.2)) + ε) + 2 * max (σ * (p.2 - 1 / 2)) 0 * σ]

/-- The three coordinate directions. -/
private def octDir : Fin 3 → SlabPos := ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)]

private lemma octCone_contDiff (σ ε : ℝ) : ContDiff ℝ 1 (octCone σ ε) := by
  have h1 : ContDiff ℝ 1 fun p : SlabPos => sqPos (-σ * Real.sin (2 * Real.pi * p.1.1)) :=
    sqPos_contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ 1 fun p : SlabPos => sqPos (-σ * Real.sin (2 * Real.pi * p.1.2)) :=
    sqPos_contDiff.comp (by fun_prop)
  have h3 : ContDiff ℝ 1 fun p : SlabPos => sqPos (σ * (p.2 - 1 / 2)) :=
    sqPos_contDiff.comp (by fun_prop)
  have h4 : ContDiff ℝ 1 fun p : SlabPos => (1 / 2 + σ * (p.2 - 1 / 2)) ^ 2 := by fun_prop
  exact (h4.mul ((h1.add h2).add contDiff_const)).add h3

private lemma fderiv_octCone (σ ε : ℝ) (p : SlabPos) (i : Fin 3) :
    fderiv ℝ (octCone σ ε) p (octDir i) = octConeD σ ε p i := by
  have hx : HasFDerivAt (fun p : SlabPos => p.1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
  have hy : HasFDerivAt (fun p : SlabPos => p.1.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
  have hz : HasFDerivAt (fun p : SlabPos => p.2) (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) p :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have h1 := (sqPos_sin_hasDerivAt σ p.1.1).comp_hasFDerivAt p hx
  have h2 := (sqPos_sin_hasDerivAt σ p.1.2).comp_hasFDerivAt p hy
  have k3 : HasDerivAt (fun z : ℝ => σ * (z - 1 / 2)) σ p.2 :=
    (((hasDerivAt_id' p.2).sub_const (1 / 2)).const_mul σ).congr_deriv (mul_one σ)
  have h3 := ((sqPos_hasDerivAt _).comp p.2 k3).comp_hasFDerivAt p hz
  have k4 : HasDerivAt (fun z : ℝ => (1 / 2 + σ * (z - 1 / 2)) ^ 2)
      (2 * (1 / 2 + σ * (p.2 - 1 / 2)) * σ) p.2 :=
    ((k3.const_add (1 / 2)).pow 2).congr_deriv (by norm_num)
  have h4 := k4.comp_hasFDerivAt p hz
  have H : HasFDerivAt (octCone σ ε) _ p := (h4.mul ((h1.add h2).add_const ε)).add h3
  rw [H.fderiv]
  fin_cases i <;> simp [octDir, octConeD]
  ring

private lemma octCone_nonneg {σ ε : ℝ} (hε : 0 ≤ ε) (p : SlabPos) : 0 ≤ octCone σ ε p := by
  have h1 := sqPos_nonneg (-σ * Real.sin (2 * Real.pi * p.1.1))
  have h2 := sqPos_nonneg (-σ * Real.sin (2 * Real.pi * p.1.2))
  have h3 := sqPos_nonneg (σ * (p.2 - 1 / 2))
  unfold octCone
  positivity

private lemma max_sin_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ) :
    max (-σ * Real.sin x) 0 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  have h1 := Real.sin_le_one x
  have h2 := Real.neg_one_le_sin x
  rcases hσ with rfl | rfl <;> linarith

private lemma octCone_aux1 {h m c s ε n σ : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hc : c ^ 2 ≤ 1)
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (hn : 0 ≤ n) (hσ : σ ^ 2 = 1) :
    (h ^ 2 * (2 * m * (-σ * (c * (2 * Real.pi))))) ^ 2 ≤ 160 * (h ^ 2 * (m ^ 2 + s + ε) + n) := by
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.1 hh.2
  have e1 : (h ^ 2 * (2 * m * (-σ * (c * (2 * Real.pi))))) ^ 2 =
      16 * Real.pi ^ 2 * (h ^ 2 * m ^ 2) * (h ^ 2 * c ^ 2) := by
    linear_combination (16 * Real.pi ^ 2 * h ^ 4 * m ^ 2 * c ^ 2) * hσ
  have h3 : h ^ 2 * c ^ 2 ≤ 1 := (mul_le_of_le_one_right (sq_nonneg _) hc).trans h2
  have h4 : 0 ≤ h ^ 2 * m ^ 2 := by positivity
  have h5 : 0 ≤ h ^ 2 * (s + ε) := by positivity
  calc _ = _ := e1
    _ ≤ 16 * 10 * (h ^ 2 * m ^ 2) * 1 := by gcongr
    _ ≤ _ := by linarith

private lemma octCone_aux2 {h s n σ : ℝ} (hs : 0 ≤ s) (hs3 : s ≤ 3) (hσ : σ ^ 2 = 1) :
    (2 * h * σ * s + 2 * n * σ) ^ 2 ≤ 160 * (h ^ 2 * s + n ^ 2) := by
  have e1 : (2 * h * σ * s + 2 * n * σ) ^ 2 = 4 * (h * s + n) ^ 2 := by
    linear_combination (4 * (h * s + n) ^ 2) * hσ
  have h1 : h ^ 2 * s * s ≤ h ^ 2 * s * 3 := mul_le_mul_of_nonneg_left hs3 (by positivity)
  have h2 : 0 ≤ h ^ 2 * s := by positivity
  rw [e1]
  nlinarith [sq_nonneg (h * s - n), sq_nonneg n]

/-- The partial derivatives are at most of the order of the square root. -/
private lemma octConeD_sq_le {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : ε ∈ Icc (0 : ℝ) 1) {p : SlabPos}
    (hp : p.2 ∈ Icc (0 : ℝ) 1) (i : Fin 3) : octConeD σ ε p i ^ 2 ≤ 160 * octCone σ ε p := by
  have hσ2 : σ ^ 2 = 1 := sq_eq_one_iff.2 hσ
  have hh : 1 / 2 + σ * (p.2 - 1 / 2) ∈ Icc (0 : ℝ) 1 := by
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hp.1, hp.2]
  have hm1 := max_sin_mem hσ (2 * Real.pi * p.1.1)
  have hm2 := max_sin_mem hσ (2 * Real.pi * p.1.2)
  have s1 := sqPos_nonneg (-σ * Real.sin (2 * Real.pi * p.1.1))
  have s2 := sqPos_nonneg (-σ * Real.sin (2 * Real.pi * p.1.2))
  have s3 := sqPos_nonneg (σ * (p.2 - 1 / 2))
  have t1 : sqPos (-σ * Real.sin (2 * Real.pi * p.1.1)) ≤ 1 := pow_le_one₀ hm1.1 hm1.2
  have t2 : sqPos (-σ * Real.sin (2 * Real.pi * p.1.2)) ≤ 1 := pow_le_one₀ hm2.1 hm2.2
  fin_cases i
  · exact octCone_aux1 hh (Real.cos_sq_le_one _) s2 hε.1 s3 hσ2
  · have h := octCone_aux1 (m := max (-σ * Real.sin (2 * Real.pi * p.1.2)) 0) hh
      (Real.cos_sq_le_one (2 * Real.pi * p.1.2)) s1 hε.1 s3 hσ2
    refine h.trans (le_of_eq ?_)
    simp only [octCone, sqPos]
    ring
  · exact octCone_aux2 (n := max (σ * (p.2 - 1 / 2)) 0) (by linarith [hε.1])
      (by linarith [hε.2]) hσ2

/-- The squared distance to the contact points, in the variables `sin 2πx`, `sin 2πy`, `z - 1/2`. -/
private def octDist (p : SlabPos) : ℝ :=
  Real.sin (2 * Real.pi * p.1.1) ^ 2 + Real.sin (2 * Real.pi * p.1.2) ^ 2 + (p.2 - 1 / 2) ^ 2

private lemma octDist_le {ε : ℝ} (hε : 0 ≤ ε) {p : SlabPos} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    1 / 64 * octDist p ≤ octCone 1 0 p + octCone (-1) ε p := by
  have a1 := sqPos_neg_add (Real.sin (2 * Real.pi * p.1.1))
  have a2 := sqPos_neg_add (Real.sin (2 * Real.pi * p.1.2))
  have a3 := sqPos_neg_add (p.2 - 1 / 2)
  have s1 := sqPos_nonneg (Real.sin (2 * Real.pi * p.1.1))
  have s2 := sqPos_nonneg (Real.sin (2 * Real.pi * p.1.2))
  have r1 := sqPos_nonneg (-Real.sin (2 * Real.pi * p.1.1))
  have r2 := sqPos_nonneg (-Real.sin (2 * Real.pi * p.1.2))
  have b1 := Real.sin_sq_le_one (2 * Real.pi * p.1.1)
  have b2 := Real.sin_sq_le_one (2 * Real.pi * p.1.2)
  have e1 : octCone 1 0 p + octCone (-1) ε p =
      p.2 ^ 2 * (sqPos (-Real.sin (2 * Real.pi * p.1.1)) +
        sqPos (-Real.sin (2 * Real.pi * p.1.2))) +
      (1 - p.2) ^ 2 * (sqPos (Real.sin (2 * Real.pi * p.1.1)) +
        sqPos (Real.sin (2 * Real.pi * p.1.2)) + ε) + (p.2 - 1 / 2) ^ 2 := by
    rw [← a3]
    simp only [octCone, neg_mul, one_mul, neg_neg]
    ring
  rw [e1, octDist]
  generalize Real.sin (2 * Real.pi * p.1.1) = s at *
  generalize Real.sin (2 * Real.pi * p.1.2) = t at *
  obtain ⟨z0, z1⟩ := hp
  have q1 : 0 ≤ (1 - p.2) ^ 2 * ε := by positivity
  have q2 : 0 ≤ p.2 ^ 2 * (sqPos (-s) + sqPos (-t)) := by positivity
  have q3 : 0 ≤ (1 - p.2) ^ 2 * (sqPos s + sqPos t) := by positivity
  by_cases hz : p.2 ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · have h1 : (1 / 16 : ℝ) ≤ p.2 ^ 2 := by nlinarith [hz.1]
    have h2 : (1 / 16 : ℝ) ≤ (1 - p.2) ^ 2 := by nlinarith [hz.2]
    have h3 := mul_le_mul_of_nonneg_right h1 (add_nonneg r1 r2)
    have h4 := mul_le_mul_of_nonneg_right h2 (add_nonneg s1 s2)
    nlinarith [sq_nonneg (p.2 - 1 / 2)]
  · have h1 : (1 / 16 : ℝ) ≤ (p.2 - 1 / 2) ^ 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with h | h <;> nlinarith
    nlinarith

/-! ### The regular potentials -/

/-- The regular potentials. -/
private def octPotential (ε : ℝ) (p : SlabPos) : ℝ :=
  octCone 1 0 p / (octCone 1 0 p + octCone (-1) ε p)

/-- Their gradients, by the quotient rule. For `ε = 0` the gradient of the singular potential. -/
private def octField (ε : ℝ) (p : SlabPos) : E3 :=
  WithLp.toLp 2 fun i =>
    (octCone (-1) ε p * octConeD 1 0 p i - octCone 1 0 p * octConeD (-1) ε p i) /
      (octCone 1 0 p + octCone (-1) ε p) ^ 2

private lemma octCone_add_pos {ε : ℝ} (hε : 0 < ε) (p : SlabPos) :
    0 < octCone 1 0 p + octCone (-1) ε p := by
  have a3 := sqPos_neg_add (p.2 - 1 / 2)
  have h1 : sqPos (p.2 - 1 / 2) ≤ octCone 1 0 p := by
    have r1 := sqPos_nonneg (-1 * Real.sin (2 * Real.pi * p.1.1))
    have r2 := sqPos_nonneg (-1 * Real.sin (2 * Real.pi * p.1.2))
    have : 0 ≤ (1 / 2 + 1 * (p.2 - 1 / 2)) ^ 2 * (sqPos (-1 * Real.sin (2 * Real.pi * p.1.1)) +
      sqPos (-1 * Real.sin (2 * Real.pi * p.1.2)) + 0) := by positivity
    rw [octCone, one_mul (p.2 - 1 / 2)] at *
    linarith
  have h2 : (1 - p.2) ^ 2 * ε + sqPos (-(p.2 - 1 / 2)) ≤ octCone (-1) ε p := by
    have r1 := sqPos_nonneg (- -1 * Real.sin (2 * Real.pi * p.1.1))
    have r2 := sqPos_nonneg (- -1 * Real.sin (2 * Real.pi * p.1.2))
    have : 0 ≤ (1 - p.2) ^ 2 * (sqPos (- -1 * Real.sin (2 * Real.pi * p.1.1)) +
      sqPos (- -1 * Real.sin (2 * Real.pi * p.1.2))) := by positivity
    have e : (1 / 2 + -1 * (p.2 - 1 / 2)) = 1 - p.2 := by ring
    rw [octCone, e, neg_one_mul (p.2 - 1 / 2), mul_add _ (_ + _) ε]
    exact add_le_add (le_add_of_nonneg_left this) le_rfl
  have h3 : 0 < (p.2 - 1 / 2) ^ 2 + (1 - p.2) ^ 2 * ε := by
    rcases eq_or_ne p.2 1 with h | h
    · rw [h]
      norm_num
    · have : 0 < (1 - p.2) ^ 2 := by
        have : 1 - p.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
        positivity
      positivity
  linarith

private lemma octPotential_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (octPotential ε) :=
  (octCone_contDiff 1 0).div ((octCone_contDiff 1 0).add (octCone_contDiff (-1) ε)) fun p =>
    (octCone_add_pos hε p).ne'

/-- The quotient rule for `a / (a + b)`. -/
private lemma fderiv_div_add {a b : SlabPos → ℝ} {p : SlabPos} (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (hd : DifferentiableAt ℝ (fun p => a p / (a p + b p)) p)
    (h : a p + b p ≠ 0) (w : SlabPos) :
    fderiv ℝ (fun p => a p / (a p + b p)) p w =
      (b p * fderiv ℝ a p w - a p * fderiv ℝ b p w) / (a p + b p) ^ 2 := by
  have h1 : HasDerivAt (fun t : ℝ => a (p + t • w)) (fderiv ℝ a p w) 0 :=
    ha.hasFDerivAt.hasLineDerivAt w
  have h2 : HasDerivAt (fun t : ℝ => b (p + t • w)) (fderiv ℝ b p w) 0 :=
    hb.hasFDerivAt.hasLineDerivAt w
  have h3 : HasDerivAt (fun t : ℝ => a (p + t • w) / (a (p + t • w) + b (p + t • w)))
      (fderiv ℝ (fun p => a p / (a p + b p)) p w) 0 :=
    hd.hasFDerivAt.hasLineDerivAt w
  have h4 := h1.div (h1.add h2) (by simpa using h)
  rw [h3.unique h4]
  simp only [Pi.add_apply, zero_smul, add_zero]
  congr 1
  ring

private lemma slabGrad_octPotential {ε : ℝ} (hε : 0 < ε) :
    slabGrad (octPotential ε) = octField ε := by
  funext p
  have h : ∀ i, fderiv ℝ (octPotential ε) p (octDir i) = octField ε p i := fun i => by
    have h1 := fderiv_div_add ((octCone_contDiff 1 0).differentiable one_ne_zero p)
      ((octCone_contDiff (-1) ε).differentiable one_ne_zero p)
      ((octPotential_contDiff hε).differentiable one_ne_zero p) (octCone_add_pos hε p).ne'
      (octDir i)
    rw [fderiv_octCone, fderiv_octCone] at h1
    exact h1
  ext i
  rw [← h i]
  fin_cases i <;> rfl

private lemma octPotential_H1 {ε : ℝ} (hε : 0 < ε) :
    unitSlab.H1 (octPotential ε) (octField ε) (fun _ => 0) (fun _ => 1) := by
  have hper : ∀ x : ℝ, Real.sin (2 * Real.pi * (x + 1)) = Real.sin (2 * Real.pi * x) := fun x => by
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have h := Slab.H1.of_contDiff unitSlab (octPotential_contDiff hε)
    (fun x y z => by
      change octPotential ε ((x + 1, y), z) = _
      simp only [octPotential, octCone, hper])
    (fun x y z => by
      change octPotential ε ((x, y + 1), z) = _
      simp only [octPotential, octCone, hper])
  have h0 : (fun y => octPotential ε (y, 0)) = fun _ => 0 := funext fun y => by
    have : octCone 1 0 (y, 0) = 0 := by
      simp only [octCone]
      rw [sqPos_of_nonpos (x := 1 * ((0 : ℝ) - 1 / 2)) (by norm_num)]
      norm_num
    rw [octPotential, this, zero_div]
  have h1 : (fun y => octPotential ε (y, unitSlab.L)) = fun _ => 1 := funext fun y => by
    have h2 : octCone (-1) ε (y, (1 : ℝ)) = 0 := by
      simp only [octCone]
      rw [sqPos_of_nonpos (x := -1 * ((1 : ℝ) - 1 / 2)) (by norm_num)]
      norm_num
    have h3 := octCone_add_pos hε (y, (1 : ℝ))
    change octPotential ε (y, (1 : ℝ)) = 1
    rw [h2, add_zero] at h3
    rw [octPotential, h2, add_zero, div_self h3.ne']
  rwa [slabGrad_octPotential hε, h0, h1] at h

/-! ### The bound of the gradients -/

private lemma quotient_sq_le {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ^ 2 ≤ 160 * a)
    (ht : t ^ 2 ≤ 160 * b) : ((b * s - a * t) / (a + b) ^ 2) ^ 2 ≤ 80 / (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [div_pow, div_le_div_iff₀ (by positivity) h]
    have h1 : (b * s - a * t) ^ 2 ≤ 80 * (a + b) ^ 3 := by
      have k1 := mul_le_mul_of_nonneg_left hs (sq_nonneg b)
      have k2 := mul_le_mul_of_nonneg_left ht (sq_nonneg a)
      have k3 : 0 ≤ (a + b) * (a - b) ^ 2 := by positivity
      nlinarith [sq_nonneg (b * s + a * t)]
    calc (b * s - a * t) ^ 2 * (a + b) ≤ 80 * (a + b) ^ 3 * (a + b) := by gcongr
      _ = _ := by ring

private lemma norm_octField_sq_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) {p : SlabPos}
    (hp : p.2 ∈ Icc (0 : ℝ) 1) (h0 : 0 < octDist p) :
    ‖octField ε p‖ ^ 2 ≤ 15360 * (octDist p)⁻¹ := by
  have h1 : ∀ i, ‖octField ε p i‖ ^ 2 ≤ 80 / (octCone 1 0 p + octCone (-1) ε p) := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    exact quotient_sq_le (octCone_nonneg le_rfl p) (octCone_nonneg hε.1 p)
      (octConeD_sq_le (Or.inl rfl) ⟨le_rfl, zero_le_one⟩ hp i)
      (octConeD_sq_le (Or.inr rfl) hε hp i)
  have h2 := octDist_le hε.1 hp
  have h3 : 80 / (octCone 1 0 p + octCone (-1) ε p) ≤ 80 / (1 / 64 * octDist p) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  have h4 : 80 / (1 / 64 * octDist p) = 5120 * (octDist p)⁻¹ := by
    field_simp
    norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  linarith [h1 0, h1 1, h1 2]

/-- The field vanishes where one of the two distances does. -/
private lemma octField_zero_eq_zero {p : SlabPos} (hp : p.2 ∈ Icc (0 : ℝ) 1)
    (h : octCone 1 0 p = 0 ∨ octCone (-1) 0 p = 0) : octField 0 p = 0 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  ext i
  have h1 := octConeD_sq_le (Or.inl rfl) h01 hp i
  have h2 := octConeD_sq_le (Or.inr rfl) h01 hp i
  change (octCone (-1) 0 p * octConeD 1 0 p i - octCone 1 0 p * octConeD (-1) 0 p i) /
    (octCone 1 0 p + octCone (-1) 0 p) ^ 2 = 0
  rcases h with h | h
  · rw [h, mul_zero] at h1
    have : octConeD 1 0 p i = 0 := by nlinarith [sq_nonneg (octConeD 1 0 p i)]
    rw [h, this]
    simp
  · rw [h, mul_zero] at h2
    have : octConeD (-1) 0 p i = 0 := by nlinarith [sq_nonneg (octConeD (-1) 0 p i)]
    rw [h, this]
    simp

private lemma octCone_eq_zero_of_mem {p : SlabPos} (hp : p ∈ octantVoids) :
    octCone 1 0 p = 0 ∨ octCone (-1) 0 p = 0 := by
  have hs : ∀ x : ℝ, Real.sin (2 * Real.pi * x) = Real.sin (2 * Real.pi * Int.fract x) :=
      fun x => by
    have h := Real.sin_sub_int_mul_two_pi (2 * Real.pi * x) ⌊x⌋
    rw [← h, Int.fract]
    ring_nf
  have hpi := Real.pi_pos
  have h1 : ∀ x : ℝ, Int.fract x < 1 / 2 → 0 ≤ Real.sin (2 * Real.pi * x) := fun x hx => by
    rw [hs]
    have := Int.fract_nonneg x
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have h2 : ∀ x : ℝ, 1 / 2 < Int.fract x → Real.sin (2 * Real.pi * x) ≤ 0 := fun x hx => by
    rw [hs, ← neg_nonneg, ← Real.sin_two_pi_sub]
    have := (Int.fract_lt_one x).le
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  rcases hp with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · left
    rw [octCone, sqPos_of_nonpos (by linarith [h1 _ a1]), sqPos_of_nonpos (by linarith [h1 _ a2]),
      sqPos_of_nonpos (by linarith)]
    ring
  · right
    rw [octCone, sqPos_of_nonpos (by linarith [h2 _ a1]), sqPos_of_nonpos (by linarith [h2 _ a2]),
      sqPos_of_nonpos (by linarith)]
    ring

/-! ### The integrable bound -/

private lemma inv_sum_sq_le {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a ^ 2 + b ^ 2 + c ^ 2)⁻¹ ≤
      |a| ^ (-(2 / 3) : ℝ) * |b| ^ (-(2 / 3) : ℝ) * |c| ^ (-(2 / 3) : ℝ) := by
  set R := a ^ 2 + b ^ 2 + c ^ 2 with hR
  have ha' := abs_pos.2 ha
  have hb' := abs_pos.2 hb
  have hc' := abs_pos.2 hc
  have hR0 : 0 < R := by positivity
  have key : ∀ x : ℝ, x ^ 2 ≤ R → |x| ^ (2 / 3 : ℝ) ≤ R ^ (1 / 3 : ℝ) := fun x hx => by
    have h1 : |x| ^ (2 / 3 : ℝ) = (x ^ 2) ^ (1 / 3 : ℝ) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (sq_nonneg _) hx (by norm_num)
  have h1 := key a (by rw [hR]; nlinarith [sq_nonneg b, sq_nonneg c])
  have h2 := key b (by rw [hR]; nlinarith [sq_nonneg a, sq_nonneg c])
  have h3 := key c (by rw [hR]; nlinarith [sq_nonneg a, sq_nonneg b])
  have h4 : R ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ) = R := by
    rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
    norm_num
  rw [Real.rpow_neg ha'.le, Real.rpow_neg hb'.le, Real.rpow_neg hc'.le, ← mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc |a| ^ (2 / 3 : ℝ) * |b| ^ (2 / 3 : ℝ) * |c| ^ (2 / 3 : ℝ)
      ≤ R ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ) := by gcongr
    _ = R := h4

private lemma integrableOn_abs_sub_rpow (c : ℝ) :
    IntegrableOn (fun x : ℝ => |x - c| ^ (-(2 / 3) : ℝ)) (Ioc 0 1) := by
  have h1 : ∀ d, IntervalIntegrable (fun x : ℝ => |x| ^ (-(2 / 3) : ℝ)) volume 0 d := by
    have h2 : ∀ d, 0 ≤ d → IntervalIntegrable (fun x : ℝ => |x| ^ (-(2 / 3) : ℝ)) volume 0 d :=
      fun d hd => by
        refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d)
          (r := -(2 / 3)) (by norm_num)).congr fun x hx => ?_
        rw [uIoc_of_le hd] at hx
        simp only [abs_of_pos hx.1]
    intro d
    rcases le_total 0 d with hd | hd
    · exact h2 d hd
    · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
      simpa only [abs_neg] using h2 (-d) (by linarith)
  have h3 : IntervalIntegrable (fun x : ℝ => |x| ^ (-(2 / 3) : ℝ)) volume (0 - c) (1 - c) :=
    (h1 _).symm.trans (h1 _)
  have h4 := h3.comp_sub_right c
  simp only [sub_add_cancel] at h4
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h4

private lemma ae_sin_ne_zero : ∀ᵐ x : ℝ, Real.sin (2 * Real.pi * x) ≠ 0 := by
  have h1 : (range fun n : ℤ => (n : ℝ) / 2).Countable := countable_range _
  filter_upwards [h1.ae_notMem volume] with x hx h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  refine hx ⟨n, ?_⟩
  have hpi := Real.pi_pos
  have : Real.pi * (n - 2 * x) = 0 := by linarith
  rcases mul_eq_zero.1 this with h2 | h2
  · exact absurd h2 hpi.ne'
  · change (n : ℝ) / 2 = x
    linarith

private lemma integrableOn_abs_sin_rpow :
    IntegrableOn (fun x : ℝ => |Real.sin (2 * Real.pi * x)| ^ (-(2 / 3) : ℝ)) (Ioc 0 1) := by
  have hi := ((integrableOn_abs_sub_rpow 0).add (integrableOn_abs_sub_rpow (1 / 2))).add
    (integrableOn_abs_sub_rpow 1)
  have hm : Measurable fun x : ℝ => |Real.sin (2 * Real.pi * x)| ^ (-(2 / 3) : ℝ) := by fun_prop
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ae_sin_ne_zero] with x hx h0
  have hpi := Real.pi_pos
  have key : ∀ c : ℝ, |x - c| ≤ 1 / 4 → |Real.sin (2 * Real.pi * x)| =
      |Real.sin (2 * Real.pi * (x - c))| →
      |Real.sin (2 * Real.pi * x)| ^ (-(2 / 3) : ℝ) ≤ |x - c| ^ (-(2 / 3) : ℝ) := by
    intro c hc hs
    have h1 : |2 * Real.pi * (x - c)| = 2 * Real.pi * |x - c| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    have h2 := Real.mul_abs_le_abs_sin (x := 2 * Real.pi * (x - c)) (by rw [h1]; nlinarith)
    have h3 : 2 / Real.pi * (2 * Real.pi * |x - c|) = 4 * |x - c| := by
      field_simp
      ring
    rw [h1, h3, ← hs] at h2
    have h4 : 0 < |x - c| := by
      refine abs_pos.2 fun h5 => h0 ?_
      rw [h5, mul_zero, Real.sin_zero, abs_zero] at hs
      exact abs_eq_zero.1 hs
    exact Real.rpow_le_rpow_of_nonpos h4 (by linarith) (by norm_num)
  have p1 : 0 ≤ |x - 0| ^ (-(2 / 3) : ℝ) := by positivity
  have p2 : 0 ≤ |x - 1 / 2| ^ (-(2 / 3) : ℝ) := by positivity
  have p3 : 0 ≤ |x - 1| ^ (-(2 / 3) : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  change _ ≤ |x - 0| ^ (-(2 / 3) : ℝ) + |x - 1 / 2| ^ (-(2 / 3) : ℝ) + |x - 1| ^ (-(2 / 3) : ℝ)
  rcases le_total x (1 / 4) with h1 | h1
  · have := key 0 (abs_le.2 ⟨by linarith [hx.1], by linarith⟩) (by rw [sub_zero])
    linarith
  rcases le_total x (3 / 4) with h2 | h2
  · have := key (1 / 2) (abs_le.2 ⟨by linarith, by linarith⟩) (by
      rw [show 2 * Real.pi * (x - 1 / 2) = 2 * Real.pi * x - Real.pi by ring, Real.sin_sub_pi,
        abs_neg])
    linarith
  · have := key 1 (abs_le.2 ⟨by linarith, by linarith [hx.2]⟩) (by
      rw [mul_sub, mul_one, Real.sin_sub_two_pi])
    linarith

/-- The bound of the squared gradients. -/
private def octBound (p : SlabPos) : ℝ :=
  |Real.sin (2 * Real.pi * p.1.1)| ^ (-(2 / 3) : ℝ) *
    |Real.sin (2 * Real.pi * p.1.2)| ^ (-(2 / 3) : ℝ) * |p.2 - 1 / 2| ^ (-(2 / 3) : ℝ)

private lemma integrable_octBound : Integrable octBound unitSlab.posMeasure := by
  change Integrable _ ((cellProb 1 1).prod (volume.restrict (Ioo (0 : ℝ) 1)))
  rw [cellProb_one_one]
  exact (Integrable.mul_prod integrableOn_abs_sin_rpow integrableOn_abs_sin_rpow).mul_prod
    ((integrableOn_abs_sub_rpow (1 / 2)).mono_set Ioo_subset_Ioc_self)

private lemma ae_unitSlab_generic : ∀ᵐ p ∂unitSlab.posMeasure, p.2 ∈ Icc (0 : ℝ) 1 ∧
    Real.sin (2 * Real.pi * p.1.1) ≠ 0 ∧ Real.sin (2 * Real.pi * p.1.2) ≠ 0 ∧ p.2 - 1 / 2 ≠ 0 := by
  have h1 : ∀ᵐ y ∂cellProb 1 1, Real.sin (2 * Real.pi * y.1) ≠ 0 ∧
      Real.sin (2 * Real.pi * y.2) ≠ 0 := by
    rw [cellProb_one_one]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae ae_sin_ne_zero),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae ae_sin_ne_zero)] with y y1 y2
    exact ⟨y1, y2⟩
  have h2 : ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 1), z - 1 / 2 ≠ 0 :=
    ae_restrict_of_ae ((Measure.ae_ne volume (1 / 2 : ℝ)).mono fun z hz => sub_ne_zero.2 hz)
  have h3 : ∀ᵐ p ∂unitSlab.posMeasure, Real.sin (2 * Real.pi * p.1.1) ≠ 0 ∧
      Real.sin (2 * Real.pi * p.1.2) ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h1
  have h4 : ∀ᵐ p ∂unitSlab.posMeasure, p.2 - 1 / 2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae h2
  filter_upwards [unitSlab.ae_mem_box, h3, h4] with p p1 p2 p3
  exact ⟨p1.2, p2.1, p2.2, p3⟩

private lemma ae_norm_octField_sq_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂unitSlab.posMeasure, ‖octField ε p‖ ^ 2 ≤ 15360 * octBound p := by
  filter_upwards [ae_unitSlab_generic] with p ⟨h1, h2, h3, h4⟩
  have h5 : 0 < octDist p := by
    unfold octDist
    positivity
  exact (norm_octField_sq_le hε h1 h5).trans
    (mul_le_mul_of_nonneg_left (inv_sum_sq_le h2 h3 h4) (by norm_num))

/-! ### The limit -/

private lemma tendsto_octField {p : SlabPos} (hp : p.2 ∈ Icc (0 : ℝ) 1) (h : 0 < octDist p) :
    Tendsto (fun ε => octField ε p) (𝓝 0) (𝓝 (octField 0 p)) := by
  have h1 : octCone 1 0 p + octCone (-1) 0 p ≠ 0 := by
    have := octDist_le le_rfl hp
    have : 0 < octCone 1 0 p + octCone (-1) 0 p := by linarith
    exact this.ne'
  have c1 : Continuous fun ε => octCone (-1) ε p := by
    unfold octCone
    fun_prop
  have c2 : ∀ i, Continuous fun ε => octConeD (-1) ε p i := fun i => by
    unfold octConeD
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · change Continuous fun ε : ℝ => 2 * (1 / 2 + -1 * (p.2 - 1 / 2)) * -1 *
        (sqPos (- -1 * Real.sin (2 * Real.pi * p.1.1)) +
          sqPos (- -1 * Real.sin (2 * Real.pi * p.1.2)) + ε) + 2 * max (-1 * (p.2 - 1 / 2)) 0 * -1
      fun_prop
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  have h2 : ContinuousAt (fun ε => (octCone (-1) ε p * octConeD 1 0 p i -
      octCone 1 0 p * octConeD (-1) ε p i) / (octCone 1 0 p + octCone (-1) ε p) ^ 2) 0 :=
    ContinuousAt.div (((c1.mul continuous_const).sub (continuous_const.mul (c2 i))).continuousAt)
      (((continuous_const.add c1).pow 2).continuousAt) (pow_ne_zero 2 h1)
  exact h2

private lemma exists_octPotential :
    ∃ (u : SlabPos → ℝ) (du : SlabPos → E3), unitSlab.H1 u du (fun _ => 0) (fun _ => 1) ∧
      du =ᵐ[unitSlab.posMeasure] octField 0 := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have hε1 : ∀ n, ε n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨(hε n).le, by
      rw [hεdef]
      exact (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ᵐ p ∂unitSlab.posMeasure, Tendsto (fun n => octField (ε n) p) atTop
      (𝓝 (octField 0 p)) := by
    filter_upwards [ae_unitSlab_generic] with p ⟨h1, h2, h3, h4⟩
    refine (tendsto_octField h1 ?_).comp hε0
    unfold octDist
    positivity
  have hH := fun n => octPotential_H1 (hε n)
  have hmeas : AEStronglyMeasurable (octField 0) unitSlab.posMeasure :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hH n).memLp_grad.aestronglyMeasurable) hlim
  have hg : MemLp (octField 0) 2 unitSlab.posMeasure := by
    refine (memLp_two_iff_integrable_sq_norm hmeas).2
      ((integrable_octBound.const_mul 15360).mono' (hmeas.norm.pow 2) ?_)
    filter_upwards [ae_norm_octField_sq_le ⟨le_rfl, zero_le_one⟩] with p hp
    rwa [Real.norm_of_nonneg (by positivity)]
  set d : ℕ → Lp E3 2 unitSlab.posMeasure := fun n => (hH n).memLp_grad.toLp _ with hd
  have hdm : ∀ n, d n ∈ unitSlab.potentialGradients := fun n =>
    ⟨_, (hH n).congr (ae_eq_refl _) (hH n).memLp_grad.coeFn_toLp.symm⟩
  have hn : ∀ n, ‖d n - hg.toLp _‖ ^ 2 =
      ∫ p, ‖octField (ε n) p - octField 0 p‖ ^ 2 ∂unitSlab.posMeasure := fun n => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (d n) (hg.toLp _), (hH n).memLp_grad.coeFn_toLp,
      hg.coeFn_toLp] with p h1 h2 h3
    simp only [real_inner_self_eq_norm_sq]
    rw [h1, Pi.sub_apply, h2, h3]
  have hI : Tendsto (fun n => ∫ p, ‖octField (ε n) p - octField 0 p‖ ^ 2 ∂unitSlab.posMeasure) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂unitSlab.posMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => 61440 * octBound p)
      (fun n => ((hH n).memLp_grad.aestronglyMeasurable.sub hmeas).norm.pow 2)
      (integrable_octBound.const_mul _) (fun n => ?_) ?_
    · filter_upwards [ae_norm_octField_sq_le (hε1 n),
        ae_norm_octField_sq_le ⟨le_rfl, zero_le_one⟩] with p h1 h2
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 := norm_sub_le (octField (ε n) p) (octField 0 p)
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (‖octField (ε n) p‖ - ‖octField 0 p‖)]
    · filter_upwards [hlim] with p hp
      have h1 := ((hp.sub_const (octField 0 p)).norm).pow 2
      simpa using h1
  have hconv : Tendsto d atTop (𝓝 (hg.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [← hn, integral_zero] at hI
    have h1 := hI.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h1
  obtain ⟨u, hu⟩ := Slab.isClosed_potentialGradients.mem_of_tendsto hconv
    (Eventually.of_forall hdm)
  exact ⟨u, _, hu, hg.coeFn_toLp⟩

/-- **Theorem 1, vacuum blocks that touch only at isolated points.** If the transport extinction of a
medium in the unit slab is at least `χmin > 0` outside the two octants, then `τ_tr^eff > 0`. -/
theorem octants_tauEff_pos (M : Medium SlabPos) {χmin : ℝ} (h0 : 0 < χmin)
    (hM : ∀ᵐ x ∂unitSlab.posMeasure, x ∉ octantVoids → χmin ≤ M.χtr x) : 0 < unitSlab.tauEff M := by
  obtain ⟨u, du, hu, hdu⟩ := exists_octPotential
  refine tauEff_pos_of_inclusions unitSlab M h0 hM hu ?_
  filter_upwards [hdu, ae_unitSlab_generic] with p h1 h2 h3
  rw [h1]
  exact octField_zero_eq_zero h2.1 (octCone_eq_zero_of_mem h3)

private lemma cellProb_square_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < cellProb 1 1 (Ioo a b ×ˢ Ioo a b) := by
  have h : Ioo a b ∩ Ioc 0 1 = Ioo a b :=
    inter_eq_left.2 fun x hx => ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  rw [cellProb_one_one, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, h,
    Real.volume_Ioo]
  have h1 : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.2 (by linarith)
  exact ENNReal.mul_pos h1.ne' h1.ne'

/-- **Theorem 1, vacuum blocks that touch only at isolated points.** If the transport extinction of a
medium in the unit slab vanishes in the two octants, then `τ_{tr,H} = 0`. -/
theorem octants_tauH_eq_zero (M : Medium SlabPos)
    (hM : ∀ᵐ x ∂unitSlab.posMeasure, x ∈ octantVoids → M.χtr x = 0) : unitSlab.tauH M = 0 := by
  have h1 : ∀ᵐ q ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (cellProb 1 1),
      (q.2, q.1) ∈ octantVoids → M.χtr (q.2, q.1) = 0 :=
    (Measure.measurePreserving_swap (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := cellProb 1 1)).quasiMeasurePreserving.ae hM
  have h2 := (ae_restrict_iff' measurableSet_Ioo).1 (Measure.ae_ae_of_ae_prod h1)
  refine intervalIntegral.integral_zero_ae ?_
  filter_upwards [h2, Measure.ae_ne volume (1 / 2 : ℝ), Measure.ae_ne volume (1 : ℝ)]
    with z hz z2 z1 hz0
  rw [uIoc_of_le unitSlab.L_pos.le] at hz0
  have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hz0.1, lt_of_le_of_ne hz0.2 z1⟩
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ y ∈ Ioo a b ×ˢ Ioo a b, (y, z) ∈ octantVoids) →
      layerHarmonic 1 1 M.χtr z = 0 := fun a b ha hab hb h => by
    refine layerHarmonic_eq_zero M.measurable_transport_χ
      ((cellProb_square_pos ha hab hb).trans_le (measure_mono_ae ?_))
    filter_upwards [hz hz'] with y hy hy1
    exact hy (h y hy1)
  have hf : ∀ {a b x : ℝ}, 0 ≤ a → b ≤ 1 → x ∈ Ioo a b → Int.fract x = x := fun ha hb hx =>
    Int.fract_eq_self.2 ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩
  rcases lt_or_gt_of_ne z2 with h | h
  · refine key 0 (1 / 2) le_rfl (by norm_num) (by norm_num) fun y hy => Or.inl ⟨?_, ?_, h⟩
    · change Int.fract y.1 < 1 / 2
      rw [hf le_rfl (by norm_num) hy.1]
      exact hy.1.2
    · change Int.fract y.2 < 1 / 2
      rw [hf le_rfl (by norm_num) hy.2]
      exact hy.2.2
  · refine key (1 / 2) 1 (by norm_num) (by norm_num) le_rfl fun y hy => Or.inr ⟨?_, ?_, h⟩
    · change 1 / 2 < Int.fract y.1
      rw [hf (by norm_num) le_rfl hy.1]
      exact hy.1.1
    · change 1 / 2 < Int.fract y.2
      rw [hf (by norm_num) le_rfl hy.2]
      exact hy.2.1

end RadiativeBounds
