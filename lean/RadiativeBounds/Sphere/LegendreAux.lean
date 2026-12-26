-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions

/-!
# Legendre polynomials: algebraic identities and moments

Derivative identities for the Legendre polynomials of Bonnet's recursion, their moments
`½ ∫_{-1}^{1} Q(t) P_ℓ(t) dt` against polynomials, and orthogonality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Polynomial

namespace RadiativeBounds

lemma legendreP_zero : legendreP 0 = 1 := by simp [legendreP]

lemma legendreP_one : legendreP 1 = X := by simp [legendreP]

/-- Bonnet's recursion without denominators. -/
lemma legendreP_bonnet (l : ℕ) :
    C ((l : ℝ) + 2) * legendreP (l + 2) =
      C (2 * (l : ℝ) + 3) * (X * legendreP (l + 1)) - C ((l : ℝ) + 1) * legendreP l := by
  have hl : (l : ℝ) + 2 ≠ 0 := by positivity
  have h1 : C ((l : ℝ) + 2) * C ((2 * (l : ℝ) + 3) / ((l : ℝ) + 2)) = C (2 * (l : ℝ) + 3) := by
    rw [← C_mul]; congr 1; field_simp
  have h2 : C ((l : ℝ) + 2) * C (((l : ℝ) + 1) / ((l : ℝ) + 2)) = C ((l : ℝ) + 1) := by
    rw [← C_mul]; congr 1; field_simp
  rw [legendreP, ← h1, ← h2]
  ring

/-- Both classical derivative identities at once:
`P'_{ℓ+1} = t P'_ℓ + (ℓ+1) P_ℓ` and `t P'_{ℓ+1} = (ℓ+1) P_{ℓ+1} + P'_ℓ`. -/
lemma derivative_legendreP_aux (l : ℕ) :
    derivative (legendreP (l + 1)) =
        X * derivative (legendreP l) + C ((l : ℝ) + 1) * legendreP l ∧
      X * derivative (legendreP (l + 1)) =
        C ((l : ℝ) + 1) * legendreP (l + 1) + derivative (legendreP l) := by
  induction l with
  | zero => simp [legendreP_zero, legendreP_one]
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih
    have hB := legendreP_bonnet l
    have hB' := congrArg derivative hB
    simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_mul, zero_add,
      one_mul] at hB'
    have hne : (C ((l : ℝ) + 2) : ℝ[X]) ≠ 0 := by
      rw [Ne, C_eq_zero]; positivity
    simp only [map_add, map_mul, map_one, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_one]
      at hB hB' h1 h2 hne ⊢
    have key1 : derivative (legendreP (l + 1 + 1)) =
        X * derivative (legendreP (l + 1)) + ((l : ℝ[X]) + 1 + 1) * legendreP (l + 1) := by
      apply mul_left_cancel₀ hne
      linear_combination hB' + ((l : ℝ[X]) + 1) * h2
    refine ⟨key1, ?_⟩
    linear_combination X * key1 - hB + X * h2 - h1

lemma derivative_legendreP_succ (l : ℕ) :
    derivative (legendreP (l + 1)) =
      X * derivative (legendreP l) + C ((l : ℝ) + 1) * legendreP l :=
  (derivative_legendreP_aux l).1

lemma X_mul_derivative_legendreP_succ (l : ℕ) :
    X * derivative (legendreP (l + 1)) =
      C ((l : ℝ) + 1) * legendreP (l + 1) + derivative (legendreP l) :=
  (derivative_legendreP_aux l).2

/-- `(1 - t²) P'_ℓ = (ℓ+1) (t P_ℓ - P_{ℓ+1})`. -/
lemma one_sub_sq_mul_derivative_legendreP (l : ℕ) :
    (1 - X ^ 2) * derivative (legendreP l) =
      C ((l : ℝ) + 1) * (X * legendreP l - legendreP (l + 1)) := by
  linear_combination X * derivative_legendreP_succ l - X_mul_derivative_legendreP_succ l

/-- The mean `½ ∫_{-1}^{1} p(t) dt` of a polynomial. -/
def polyMean : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := (1 / 2) * ∫ t in (-1 : ℝ)..1, p.eval t
  map_add' p q := by
    simp only [eval_add]
    rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)]
    ring
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, intervalIntegral.integral_const_mul, RingHom.id_apply]
    ring

lemma polyMean_apply (p : ℝ[X]) : polyMean p = (1 / 2) * ∫ t in (-1 : ℝ)..1, p.eval t := rfl

lemma polyMean_C_mul (c : ℝ) (p : ℝ[X]) : polyMean (C c * p) = c * polyMean p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma polyMean_one : polyMean 1 = 1 := by
  simp [polyMean_apply]; norm_num

/-- Integration by parts on `[-1, 1]` with the weight `1 - t²`. -/
lemma polyMean_by_parts (p : ℝ[X]) :
    polyMean ((1 - X ^ 2) * derivative p - C 2 * (X * p)) = 0 := by
  have h : ((1 - X ^ 2) * derivative p - C 2 * (X * p)) = derivative ((1 - X ^ 2) * p) := by
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow]
    simp
    ring
  rw [h, polyMean_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Polynomial.hasDerivAt _ t)
      ((Polynomial.continuous _).intervalIntegrable _ _)]
  simp

lemma polyLinear_ext {L M : ℝ[X] →ₗ[ℝ] ℝ} (h : ∀ k : ℕ, L (X ^ k) = M (X ^ k)) : L = M := by
  refine Polynomial.lhom_ext' fun k => LinearMap.ext_ring ?_
  simpa [monomial_one_right_eq_X_pow] using h k

/-- A normalized linear functional that satisfies the integration by parts rule is the mean. -/
lemma eq_polyMean {L : ℝ[X] →ₗ[ℝ] ℝ} (h1 : L 1 = 1)
    (h2 : ∀ p : ℝ[X], L ((1 - X ^ 2) * derivative p - C 2 * (X * p)) = 0) : L = polyMean := by
  have hC : ∀ (M : ℝ[X] →ₗ[ℝ] ℝ) (c : ℝ) (p : ℝ[X]), M (C c * p) = c * M p := by
    intro M c p; rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have key : ∀ M : ℝ[X] →ₗ[ℝ] ℝ,
      (∀ p : ℝ[X], M ((1 - X ^ 2) * derivative p - C 2 * (X * p)) = 0) →
      M (X ^ 1) = 0 ∧ ∀ k : ℕ, ((k : ℝ) + 3) * M (X ^ (k + 2)) = ((k : ℝ) + 1) * M (X ^ k) := by
    intro M hM
    constructor
    · have h := hM 1
      have e : ((1 - X ^ 2) * derivative 1 - C 2 * (X * 1) : ℝ[X]) = C (-2) * X ^ 1 := by
        simp only [derivative_one, map_neg]; ring
      rw [e, hC] at h
      linarith
    · intro k
      have h := hM (X ^ (k + 1))
      have e : ((1 - X ^ 2) * derivative (X ^ (k + 1)) - C 2 * (X * X ^ (k + 1)) : ℝ[X]) =
          C ((k : ℝ) + 1) * X ^ k - C ((k : ℝ) + 3) * X ^ (k + 2) := by
        rw [derivative_X_pow, Nat.add_sub_cancel]
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one, map_ofNat]
        ring
      rw [e, map_sub, hC, hC] at h
      linarith
  obtain ⟨hL1, hL⟩ := key L h2
  obtain ⟨hM1, hM⟩ := key polyMean polyMean_by_parts
  refine polyLinear_ext fun k => ?_
  induction k using Nat.twoStepInduction with
  | zero => rw [pow_zero, h1, polyMean_one]
  | one => rw [hL1, hM1]
  | more k ih _ =>
    have hk : (k : ℝ) + 3 ≠ 0 := by positivity
    apply mul_left_cancel₀ hk
    rw [hL k, hM k, ih]

/-- First relation between the moments of the Legendre polynomials, for `Q = t^k`. -/
lemma polyMean_legendreP_rel (l : ℕ) (k : ℝ) (Q : ℝ[X]) (hQ : X * derivative Q = C k * Q) :
    polyMean (derivative Q * legendreP l) =
      ((l : ℝ) + 1) * polyMean (Q * legendreP (l + 1)) +
        (k + 1 - l) * polyMean (Q * (X * legendreP l)) := by
  have h := polyMean_by_parts (Q * legendreP l)
  have e : ((1 - X ^ 2) * derivative (Q * legendreP l) - C 2 * (X * (Q * legendreP l))) =
      derivative Q * legendreP l - C ((l : ℝ) + 1) * (Q * legendreP (l + 1)) -
        C (k + 1 - l) * (Q * (X * legendreP l)) := by
    have h1 := one_sub_sq_mul_derivative_legendreP l
    rw [derivative_mul]
    simp only [map_add, map_sub, map_one, map_ofNat, map_natCast] at h1 ⊢
    linear_combination Q * h1 - X * legendreP l * hQ
  rw [e, map_sub, map_sub, polyMean_C_mul, polyMean_C_mul] at h
  linarith

/-- The moment recursion `k M(t^{k-1} P_ℓ) = (ℓ+k+2) M(t^k P_{ℓ+1})`, written for `Q = t^k`. -/
lemma polyMean_legendreP_rec (l : ℕ) : ∀ (k : ℝ) (Q : ℝ[X]), 0 ≤ k →
    X * derivative Q = C k * Q →
    polyMean (derivative Q * legendreP l) = (l + k + 2) * polyMean (Q * legendreP (l + 1)) := by
  induction l with
  | zero =>
    intro k Q _ hQ
    have h := polyMean_legendreP_rel 0 k Q hQ
    simp only [legendreP_zero, legendreP_one, zero_add, mul_one, Nat.cast_zero] at h ⊢
    rw [h]; ring
  | succ l ih =>
    intro k Q hk hQ
    have hA := ih (k + 1) (X * Q) (by linarith) (by
      rw [derivative_mul, derivative_X, one_mul, hQ, map_add, map_one]; ring)
    have hd : derivative (X * Q) = C (k + 1) * Q := by
      rw [derivative_mul, derivative_X, one_mul, hQ, map_add, map_one]; ring
    have hm : X * Q * legendreP (l + 1) = Q * (X * legendreP (l + 1)) := by ring
    rw [hd, mul_assoc, polyMean_C_mul, hm] at hA
    have hB : (2 * (l : ℝ) + 3) * polyMean (Q * (X * legendreP (l + 1))) =
        ((l : ℝ) + 2) * polyMean (Q * legendreP (l + 1 + 1)) +
          ((l : ℝ) + 1) * polyMean (Q * legendreP l) := by
      rw [← polyMean_C_mul, ← polyMean_C_mul, ← polyMean_C_mul, ← map_add]
      congr 1
      linear_combination (-Q) * legendreP_bonnet l
    have hD := polyMean_legendreP_rel (l + 1) k Q hQ
    have hl : (l : ℝ) + 2 ≠ 0 := by positivity
    push_cast at hD ⊢
    rw [hD]
    apply mul_left_cancel₀ hl
    linear_combination (k + 1) * hB + ((l : ℝ) + 1) * hA

/-- The Legendre differential equation in integrated form. -/
lemma derivative_one_sub_sq_mul_derivative_legendreP (l : ℕ) :
    derivative ((1 - X ^ 2) * derivative (legendreP l)) =
      C (-((l : ℝ) * (l + 1))) * legendreP l := by
  rw [one_sub_sq_mul_derivative_legendreP, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_sub, derivative_mul, derivative_X, one_mul, derivative_legendreP_succ]
  simp only [map_add, map_mul, map_neg, map_one, map_natCast]
  ring

lemma polyMean_legendreP_mul_of_ne {k l : ℕ} (hkl : k ≠ l) :
    polyMean (legendreP k * legendreP l) = 0 := by
  have h1 := polyMean_by_parts (derivative (legendreP k) * legendreP l)
  have h2 := polyMean_by_parts (derivative (legendreP l) * legendreP k)
  have e : ((1 - X ^ 2) * derivative (derivative (legendreP k) * legendreP l) -
        C 2 * (X * (derivative (legendreP k) * legendreP l))) -
      ((1 - X ^ 2) * derivative (derivative (legendreP l) * legendreP k) -
        C 2 * (X * (derivative (legendreP l) * legendreP k))) =
      C ((l : ℝ) * (l + 1) - (k : ℝ) * (k + 1)) * (legendreP k * legendreP l) := by
    have hk := derivative_one_sub_sq_mul_derivative_legendreP k
    have hl := derivative_one_sub_sq_mul_derivative_legendreP l
    simp only [derivative_mul, derivative_one, derivative_X_pow, map_add, map_mul,
      map_neg, map_one, map_natCast, map_sub, map_ofNat, Nat.cast_ofNat, zero_sub] at hk hl ⊢
    norm_num at hk hl ⊢
    linear_combination legendreP l * hk - legendreP k * hl
  have h3 := congrArg polyMean e
  rw [map_sub, h1, h2, polyMean_C_mul, sub_zero] at h3
  have hne : (l : ℝ) * (l + 1) - (k : ℝ) * (k + 1) ≠ 0 := by
    have : ((l : ℝ) - k) * (l + k + 1) ≠ 0 := by
      apply mul_ne_zero
      · rw [sub_ne_zero]; exact_mod_cast hkl.symm
      · positivity
    intro h; apply this; linear_combination h
  exact (mul_eq_zero.mp h3.symm).resolve_left hne

lemma polyMean_legendreP_sq (l : ℕ) :
    polyMean (legendreP l * legendreP l) = 1 / (2 * (l : ℝ) + 1) := by
  induction l with
  | zero => simp [legendreP_zero, polyMean_one]
  | succ l ih =>
    -- `(2ℓ+3) M(t P_{ℓ+1} P_ℓ) = (ℓ+1) M(P_ℓ²)`
    have h1 : (2 * (l : ℝ) + 3) * polyMean (X * legendreP (l + 1) * legendreP l) =
        ((l : ℝ) + 1) * polyMean (legendreP l * legendreP l) := by
      have h := polyMean_legendreP_mul_of_ne (k := l + 2) (l := l) (by omega)
      have e : C (2 * (l : ℝ) + 3) * (X * legendreP (l + 1) * legendreP l) =
          C ((l : ℝ) + 2) * (legendreP (l + 2) * legendreP l) +
            C ((l : ℝ) + 1) * (legendreP l * legendreP l) := by
        linear_combination (-legendreP l) * legendreP_bonnet l
      have h' := congrArg polyMean e
      rwa [polyMean.map_add, polyMean_C_mul, polyMean_C_mul, polyMean_C_mul, h, mul_zero,
        zero_add] at h'
    -- `(ℓ+1) M(P_{ℓ+1}²) = (2ℓ+1) M(t P_ℓ P_{ℓ+1})`
    have h2 : ((l : ℝ) + 1) * polyMean (legendreP (l + 1) * legendreP (l + 1)) =
        (2 * (l : ℝ) + 1) * polyMean (X * legendreP (l + 1) * legendreP l) := by
      rcases l with _ | m
      · simp [legendreP_zero, legendreP_one]
      · have h := polyMean_legendreP_mul_of_ne (k := m) (l := m + 2) (by omega)
        have e : C ((m : ℝ) + 2) * (legendreP (m + 2) * legendreP (m + 2)) =
            C (2 * (m : ℝ) + 3) * (X * legendreP (m + 2) * legendreP (m + 1)) -
              C ((m : ℝ) + 1) * (legendreP m * legendreP (m + 2)) := by
          linear_combination (legendreP (m + 2)) * legendreP_bonnet m
        have h' := congrArg polyMean e
        rw [polyMean.map_sub, polyMean_C_mul, polyMean_C_mul, polyMean_C_mul, h, mul_zero,
          sub_zero] at h'
        push_cast
        linear_combination h'
    rw [ih] at h1
    have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    have hl2 : 2 * (l : ℝ) + 1 ≠ 0 := by positivity
    have hl3 : 2 * (l : ℝ) + 3 ≠ 0 := by positivity
    have h3 : polyMean (X * legendreP (l + 1) * legendreP l) =
        ((l : ℝ) + 1) / ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 3)) := by
      field_simp
      field_simp at h1
      linear_combination h1
    rw [h3] at h2
    have h4 : polyMean (legendreP (l + 1) * legendreP (l + 1)) = 1 / (2 * (l : ℝ) + 3) := by
      apply mul_left_cancel₀ hl1
      rw [h2]; field_simp
    rw [h4]
    push_cast
    congr 1
    ring

end RadiativeBounds
