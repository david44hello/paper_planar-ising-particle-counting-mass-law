-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FKGLaw

@[expose] public section

/-!
# Two densities that are revealed step by step

Let `W_j` and `φ_j` be martingales with the values one at the time zero, and suppose that `W_{j+1} / W_j` is bounded above and below.
Then `∫ φ_q W_q - 1` is small, if the increments of `φ` are very small in the mean, the increments of `W` are small in the mean, and
`φ_j` is close to one (`reveal_bound`). The product of the last two bounds enters, and a factor that is the number of steps divided by
the logarithm of a threshold for `W`. The potential `w (log w - α)⁺` bounds the probability that `W` ever exceeds the threshold.
-/

open MeasureTheory

namespace IsingParticleCounting

/-! ### The potential -/

/-- `w (log w - α)⁺`. -/
noncomputable def tailLog (α w : ℝ) : ℝ := w * max (Real.log w - α) 0

/-- A slope of the convex function `tailLog α`. -/
noncomputable def tailSlope (α w : ℝ) : ℝ := if Real.log w ≤ α then 0 else Real.log w - α + 1

theorem mul_log_sub_le {C w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') (h1 : Real.log w' ≤ C + Real.log w) (hle : w ≤ w') :
    w' * (Real.log w' - Real.log w) ≤ (1 + C) * (w' - w) := by
  have h2 : Real.log w' - Real.log w ≤ (w' - w) / w := by
    rw [← Real.log_div hw'.ne' hw.ne', sub_div, div_self hw.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hw' hw)
  have h3 : w * (Real.log w' - Real.log w) ≤ w' - w := by
    calc w * (Real.log w' - Real.log w) ≤ w * ((w' - w) / w) := mul_le_mul_of_nonneg_left h2 hw.le
      _ = w' - w := by field_simp
  have h4 : (w' - w) * (Real.log w' - Real.log w) ≤ (w' - w) * C := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

theorem tailLog_le {α C w w' : ℝ} (hC : 0 ≤ C) (hw : 0 < w) (hw' : 0 < w') (h1 : w' ≤ Real.exp C * w) :
    tailLog α w' ≤ tailLog α w + tailSlope α w * (w' - w) + (1 + C) * |w' - w| := by
  have hl : Real.log w' ≤ C + Real.log w := by
    have := Real.log_le_log hw' h1
    rwa [Real.log_mul (Real.exp_pos C).ne' hw.ne', Real.log_exp] at this
  have habs := abs_nonneg (w' - w)
  have hle_abs := le_abs_self (w' - w)
  have hneg_abs := neg_abs_le (w' - w)
  have hCa : 0 ≤ (1 + C) * |w' - w| := by positivity
  unfold tailLog tailSlope
  by_cases hx : Real.log w ≤ α
  · rw [ite_eq_left hx, max_eq_right (by linarith : Real.log w - α ≤ 0)]
    by_cases hx' : Real.log w' ≤ α
    · rw [max_eq_right (by linarith : Real.log w' - α ≤ 0)]
      linarith
    · have hlt : Real.log w < Real.log w' := by linarith
      have hww : w ≤ w' := ((Real.log_lt_log_iff hw hw').1 hlt).le
      rw [max_eq_left (by linarith : 0 ≤ Real.log w' - α)]
      have h2 := mul_log_sub_le hw hw' hl hww
      have h3 : w' * (Real.log w' - α) ≤ w' * (Real.log w' - Real.log w) := mul_le_mul_of_nonneg_left (by linarith) hw'.le
      rw [abs_of_nonneg (by linarith)]
      linarith
  · rw [ite_eq_right hx, max_eq_left (by linarith : 0 ≤ Real.log w - α)]
    by_cases hx' : Real.log w' ≤ α
    · rw [max_eq_right (by linarith : Real.log w' - α ≤ 0)]
      have h2 : 0 ≤ w' * (Real.log w - α) := mul_nonneg hw'.le (by linarith)
      have h3 : 0 ≤ C * |w' - w| := by positivity
      nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ Real.log w' - α)]
      rcases le_total w w' with hww | hww
      · have h2 := mul_log_sub_le hw hw' hl hww
        rw [abs_of_nonneg (by linarith)]
        nlinarith
      · have h2 : Real.log w' ≤ Real.log w := Real.log_le_log hw' hww
        have h3 : w' * (Real.log w' - Real.log w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw'.le (by linarith)
        have h4 : 0 ≤ C * |w' - w| := by positivity
        nlinarith

/-! ### The sum after the threshold -/

/-- If `a_j ∈ {0, 1}` is decreasing, the sum of the increments of `φ` with `a_j = 0` is the increment after the first such `j`. -/
theorem abs_sum_after_le (a φ : ℕ → ℝ) {y : ℝ} (q : ℕ) (h01 : ∀ j, a j = 0 ∨ a j = 1) (hanti : ∀ j, a (j + 1) ≤ a j)
    (hφ : ∀ j ≤ q, |φ j - 1| ≤ y) :
    |∑ j ∈ Finset.range q, (φ (j + 1) - φ j) * (1 - a j)| ≤ 2 * y * (1 - a q) := by
  have key : ∀ n ≤ q, (a n = 1 → ∑ j ∈ Finset.range n, (φ (j + 1) - φ j) * (1 - a j) = 0) ∧
      (a n = 0 → |∑ j ∈ Finset.range n, (φ (j + 1) - φ j) * (1 - a j) - (φ n - 1)| ≤ y) := by
    intro n
    induction n with
    | zero => exact fun h0 => ⟨fun _ => by simp, fun _ => by simpa [abs_sub_comm] using hφ 0 h0⟩
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ]
      rcases h01 n with h0 | h1
      · refine ⟨fun h => ?_, fun _ => ?_⟩
        · have := hanti n
          rw [h0, h] at this
          linarith
        · have := ih'.2 h0
          rw [h0]
          have e : ∑ j ∈ Finset.range n, (φ (j + 1) - φ j) * (1 - a j) + (φ (n + 1) - φ n) * (1 - 0) - (φ (n + 1) - 1) =
              ∑ j ∈ Finset.range n, (φ (j + 1) - φ j) * (1 - a j) - (φ n - 1) := by ring
          rwa [e]
      · have := ih'.1 h1
        rw [this, h1]
        refine ⟨fun _ => by ring, fun _ => ?_⟩
        have h2 := hφ (n + 1) hn
        rw [sub_self, mul_zero, add_zero, zero_sub, abs_neg]
        exact h2
  rcases h01 q with h0 | h1
  · have h2 := (key q le_rfl).2 h0
    have h3 := hφ q le_rfl
    rw [h0]
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · rw [(key q le_rfl).1 h1, h1]
    simp

/-! ### The bound -/

section Reveal

variable {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)}

/-- The indicator of the event that `W_1, …, W_j` are at most `L`. -/
noncomputable def belowInd (L : ℝ) (W : ℕ → (S → Bool) → ℝ) : ℕ → (S → Bool) → ℝ
  | 0, _ => 1
  | j + 1, σ => if W (j + 1) σ ≤ L then belowInd L W j σ else 0

omit [DecidableEq S] in
theorem belowInd_zero_or_one (L : ℝ) (W : ℕ → (S → Bool) → ℝ) (j : ℕ) (σ : S → Bool) :
    belowInd L W j σ = 0 ∨ belowInd L W j σ = 1 := by
  induction j with
  | zero => exact Or.inr rfl
  | succ j ih => by_cases h : W (j + 1) σ ≤ L <;> simp [belowInd, h, ih]

omit [DecidableEq S] in
theorem belowInd_succ_le (L : ℝ) (W : ℕ → (S → Bool) → ℝ) (j : ℕ) (σ : S → Bool) :
    belowInd L W (j + 1) σ ≤ belowInd L W j σ := by
  rcases belowInd_zero_or_one L W j σ with h0 | h0 <;> by_cases h : W (j + 1) σ ≤ L <;> simp [belowInd, h, h0]

omit [DecidableEq S] in
theorem belowInd_mul_le {L : ℝ} (hL : 1 ≤ L) {W : ℕ → (S → Bool) → ℝ} (h0 : ∀ σ, W 0 σ = 1) (j : ℕ) (σ : S → Bool) :
    belowInd L W j σ * W j σ ≤ L := by
  cases j with
  | zero => simpa [belowInd, h0] using hL
  | succ j =>
    by_cases h : W (j + 1) σ ≤ L
    · rcases belowInd_zero_or_one L W (j + 1) σ with h1 | h1 <;> rw [h1] <;> linarith
    · simp only [belowInd, ite_eq_right h, zero_mul]
      linarith

omit [DecidableEq S] in
theorem dependsOn_belowInd (L : ℝ) {W : ℕ → (S → Bool) → ℝ} {P : ℕ → Finset S} (hP : Monotone P)
    (hW : ∀ j, DependsOn (W j) (P j : Set S)) (j : ℕ) : DependsOn (belowInd L W j) (P j : Set S) := by
  induction j with
  | zero => exact fun _ _ _ => rfl
  | succ j ih =>
    intro σ τ hστ
    have h1 := hW (j + 1) hστ
    have h2 := dependsOn_mono (hP (Nat.le_succ j)) ih hστ
    simp only [belowInd, h1, h2]

/-- **The product of two revealed densities.** -/
theorem reveal_bound [IsProbabilityMeasure μ] {P : ℕ → Finset S} (hP : Monotone P) {W φ : ℕ → (S → Bool) → ℝ} (q : ℕ)
    (hW : ∀ j, DependsOn (W j) (P j : Set S)) (hφ : ∀ j, DependsOn (φ j) (P j : Set S)) (hpos : ∀ j σ, 0 < W j σ)
    (hW0 : ∀ σ, W 0 σ = 1) (hφ0 : ∀ σ, φ 0 σ = 1)
    (hmart : ∀ j < q, ∀ G : (S → Bool) → ℝ, DependsOn G (P j : Set S) → ∫ σ, G σ * W (j + 1) σ ∂μ = ∫ σ, G σ * W j σ ∂μ)
    {C α ρ κ δ y : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hαρ : α < ρ) (hstep : ∀ j < q, ∀ σ, W (j + 1) σ ≤ Real.exp C * W j σ)
    (hφy : ∀ j ≤ q, ∀ σ, |φ j σ - 1| ≤ y)
    (hκ : ∀ j < q, ∫ σ, |φ (j + 1) σ - φ j σ| ∂μ ≤ κ) (hδ : ∀ j < q, ∫ σ, |W (j + 1) σ - W j σ| ∂μ ≤ δ) :
    |∫ σ, φ q σ * W q σ ∂μ - 1| ≤ q * (Real.exp C * Real.exp ρ * κ) + 2 * y * ((1 + C) * (q * δ) / (ρ - α)) := by
  set L := Real.exp ρ with hL
  have hL1 : 1 ≤ L := Real.one_le_exp (by linarith)
  set a := belowInd L W with ha
  have ha01 := belowInd_zero_or_one L W
  have hadep := dependsOn_belowInd L hP hW
  have hy0 : 0 ≤ y := by
    have σ₀ : S → Bool := fun _ => true
    exact (abs_nonneg _).trans (hφy 0 (Nat.zero_le _) σ₀)
  -- all functions depend on finitely many spins
  have hint : ∀ {F : (S → Bool) → ℝ} {j : ℕ}, DependsOn F (P j : Set S) → Integrable F μ := fun hF => integrable_of_dependsOn μ hF
  have up : ∀ {F : (S → Bool) → ℝ} {j k : ℕ}, j ≤ k → DependsOn F (P j : Set S) → DependsOn F (P k : Set S) :=
    fun hjk hF => dependsOn_mono (hP hjk) hF
  have op2 : ∀ {F G : (S → Bool) → ℝ} {j : ℕ} (op : ℝ → ℝ → ℝ), DependsOn F (P j : Set S) → DependsOn G (P j : Set S) →
      DependsOn (fun σ => op (F σ) (G σ)) (P j : Set S) := fun op hF hG => dependsOn_op₂ op hF hG
  -- the martingale property over several steps
  have hmart' : ∀ j k, j ≤ k → k ≤ q → ∀ G : (S → Bool) → ℝ, DependsOn G (P j : Set S) →
      ∫ σ, G σ * W k σ ∂μ = ∫ σ, G σ * W j σ ∂μ := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun _ _ _ => rfl
    | succ k hjk ih =>
      intro hk G hG
      rw [hmart k (by omega) G (up hjk hG), ih (by omega) G hG]
  have hmean : ∀ k ≤ q, ∫ σ, W k σ ∂μ = 1 := by
    intro k hk
    have := hmart' 0 k (Nat.zero_le _) hk (fun _ => 1) fun _ _ _ => rfl
    simpa [hW0] using this
  -- the event that the threshold is reached
  have hD : ∀ n ≤ q, ∫ σ, a n σ * tailLog α (W n σ) ∂μ + (ρ - α) * ∫ σ, W n σ * (1 - a n σ) ∂μ ≤ (1 + C) * (n * δ) := by
    intro n
    induction n with
    | zero =>
      intro _
      have e1 : ∀ σ, a 0 σ * tailLog α (W 0 σ) = 0 := fun σ => by
        rw [hW0]; simp [tailLog, hα]
      have e2 : ∀ σ, W 0 σ * (1 - a 0 σ) = 0 := fun σ => by simp [ha, belowInd]
      simp [e1, e2]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have hnn : n ≤ n + 1 := Nat.le_succ n
      have dW := up hnn (hW n)
      have dW' := hW (n + 1)
      have da := up hnn (hadep n)
      have da' := hadep (n + 1)
      -- the pointwise inequality
      have hpt : ∀ σ, a (n + 1) σ * tailLog α (W (n + 1) σ) + (ρ - α) * (W (n + 1) σ * (1 - a (n + 1) σ)) ≤
          a n σ * tailLog α (W n σ) + a n σ * tailSlope α (W n σ) * W (n + 1) σ - a n σ * tailSlope α (W n σ) * W n σ +
            (1 + C) * |W (n + 1) σ - W n σ| + (ρ - α) * (W (n + 1) σ * (1 - a n σ)) := by
        intro σ
        have h1 := tailLog_le (α := α) hC (hpos n σ) (hpos (n + 1) σ) (hstep n (by omega) σ)
        have h2 : 0 ≤ (1 + C) * |W (n + 1) σ - W n σ| := by positivity
        rcases ha01 n σ with h0 | h0
        · have h3 : a (n + 1) σ = 0 := le_antisymm ((belowInd_succ_le L W n σ).trans h0.le)
            (by rcases ha01 (n + 1) σ with h | h <;> rw [ha, h]; exact zero_le_one)
          rw [show a n σ = 0 from h0, h3]
          linarith
        · by_cases hle : W (n + 1) σ ≤ L
          · have h3 : a (n + 1) σ = 1 := by simp only [ha, belowInd, ite_eq_left hle]; exact h0
            rw [show a n σ = 1 from h0, h3]
            linarith
          · have h3 : a (n + 1) σ = 0 := by simp only [ha, belowInd, ite_eq_right hle]
            rw [show a n σ = 1 from h0, h3]
            have h4 : ρ ≤ Real.log (W (n + 1) σ) := by
              rw [Real.le_log_iff_exp_le (hpos _ _)]
              exact (not_le.1 hle).le
            have h5 : (ρ - α) * W (n + 1) σ ≤ tailLog α (W (n + 1) σ) := by
              rw [tailLog, max_eq_left (by linarith : 0 ≤ Real.log (W (n + 1) σ) - α), mul_comm]
              exact mul_le_mul_of_nonneg_left (by linarith) (hpos _ _).le
            linarith
      have dG : DependsOn (fun σ => a n σ * tailSlope α (W n σ)) (P n : Set S) :=
        op2 (fun s t => s * tailSlope α t) (hadep n) (hW n)
      have i1 : Integrable (fun σ => a (n + 1) σ * tailLog α (W (n + 1) σ)) μ := hint (op2 (fun s t => s * tailLog α t) da' dW')
      have i2 : Integrable (fun σ => W (n + 1) σ * (1 - a (n + 1) σ)) μ := hint (op2 (fun s t => s * (1 - t)) dW' da')
      have i3 : Integrable (fun σ => a n σ * tailLog α (W n σ)) μ := hint (op2 (fun s t => s * tailLog α t) da dW)
      have i4 : Integrable (fun σ => a n σ * tailSlope α (W n σ) * W (n + 1) σ) μ := hint (op2 (fun s t => s * t) (up hnn dG) dW')
      have i5 : Integrable (fun σ => a n σ * tailSlope α (W n σ) * W n σ) μ := hint (op2 (fun s t => s * t) (up hnn dG) dW)
      have i6 : Integrable (fun σ => |W (n + 1) σ - W n σ|) μ := hint (op2 (fun s t => |s - t|) dW' dW)
      have i7 : Integrable (fun σ => W (n + 1) σ * (1 - a n σ)) μ := hint (op2 (fun s t => s * (1 - t)) dW' da)
      have hmono := integral_mono (i1.add (i2.const_mul (ρ - α)))
        ((((i3.add i4).sub i5).add (i6.const_mul (1 + C))).add (i7.const_mul (ρ - α))) hpt
      have eL : ∫ σ, ((fun σ => a (n + 1) σ * tailLog α (W (n + 1) σ)) + fun σ => (ρ - α) * (W (n + 1) σ * (1 - a (n + 1) σ))) σ ∂μ =
          ∫ σ, a (n + 1) σ * tailLog α (W (n + 1) σ) ∂μ + (ρ - α) * ∫ σ, W (n + 1) σ * (1 - a (n + 1) σ) ∂μ := by
        rw [integral_add' i1 (i2.const_mul _), integral_const_mul]
      rw [eL, integral_add' (((i3.add i4).sub i5).add (i6.const_mul (1 + C))) (i7.const_mul (ρ - α)),
        integral_add' ((i3.add i4).sub i5) (i6.const_mul (1 + C)), integral_sub' (i3.add i4) i5, integral_add' i3 i4,
        integral_const_mul, integral_const_mul, hmart n (by omega) _ dG] at hmono
      have e7 : ∫ σ, W (n + 1) σ * (1 - a n σ) ∂μ = ∫ σ, W n σ * (1 - a n σ) ∂μ := by
        have := hmart n (by omega) (fun σ => 1 - a n σ) (dependsOn_op (fun t => 1 - t) (hadep n))
        simpa only [mul_comm] using this
      rw [e7] at hmono
      have h6 := mul_le_mul_of_nonneg_left (hδ n (by omega)) (by linarith : 0 ≤ 1 + C)
      push_cast
      linarith
  have hexc : ∫ σ, W q σ * (1 - a q σ) ∂μ ≤ (1 + C) * (q * δ) / (ρ - α) := by
    rw [le_div_iff₀ (by linarith)]
    have h1 := hD q le_rfl
    have h2 : 0 ≤ ∫ σ, a q σ * tailLog α (W q σ) ∂μ := integral_nonneg fun σ => by
      have : 0 ≤ a q σ := by rcases ha01 q σ with h | h <;> rw [ha, h]; exact zero_le_one
      exact mul_nonneg this (mul_nonneg (hpos _ _).le (le_max_right _ _))
    linarith
  -- the decomposition
  have hdec : ∀ σ, φ q σ * W q σ - W q σ =
      ∑ j ∈ Finset.range q, (φ (j + 1) σ - φ j σ) * a j σ * W q σ +
        W q σ * ∑ j ∈ Finset.range q, (φ (j + 1) σ - φ j σ) * (1 - a j σ) := by
    intro σ
    have h1 := Finset.sum_range_sub (fun j => φ j σ) q
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have h2 : ∀ j ∈ Finset.range q, (φ (j + 1) σ - φ j σ) * a j σ * W q σ + W q σ * ((φ (j + 1) σ - φ j σ) * (1 - a j σ)) =
        (φ (j + 1) σ - φ j σ) * W q σ := fun j _ => by ring
    rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, h1, hφ0]
    ring
  have dinc : ∀ j, DependsOn (fun σ => (φ (j + 1) σ - φ j σ) * a j σ) (P (j + 1) : Set S) := fun j =>
    op2 (fun s t => s * t) (op2 (fun s t => s - t) (hφ (j + 1)) (up (Nat.le_succ j) (hφ j))) (up (Nat.le_succ j) (hadep j))
  have iterm : ∀ j ∈ Finset.range q, Integrable (fun σ => (φ (j + 1) σ - φ j σ) * a j σ * W q σ) μ := fun j hj =>
    hint (op2 (fun s t => s * t) (up (Finset.mem_range.1 hj) (dinc j)) (hW q))
  have dafter : DependsOn (fun σ => ∑ j ∈ Finset.range q, (φ (j + 1) σ - φ j σ) * (1 - a j σ)) (P q : Set S) := by
    intro σ τ hστ
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have h3 : a j σ = a j τ := up hj'.le (hadep j) hστ
    simp only [up hj' (hφ (j + 1)) hστ, up hj'.le (hφ j) hστ, h3]
  have iafter : Integrable (fun σ => W q σ * ∑ j ∈ Finset.range q, (φ (j + 1) σ - φ j σ) * (1 - a j σ)) μ :=
    hint (op2 (fun s t => s * t) (hW q) dafter)
  have hmain : ∫ σ, φ q σ * W q σ ∂μ - 1 = ∑ j ∈ Finset.range q, ∫ σ, (φ (j + 1) σ - φ j σ) * a j σ * W q σ ∂μ +
      ∫ σ, W q σ * ∑ j ∈ Finset.range q, (φ (j + 1) σ - φ j σ) * (1 - a j σ) ∂μ := by
    have h1 : ∫ σ, φ q σ * W q σ ∂μ - 1 = ∫ σ, (φ q σ * W q σ - W q σ) ∂μ := by
      rw [integral_sub (hint (op2 (fun s t => s * t) (hφ q) (hW q))) (hint (hW q)), hmean q le_rfl]
    rw [h1, ← integral_finsetSum _ iterm, ← integral_add (integrable_finsetSum _ iterm) iafter]
    exact integral_congr_ae (Filter.Eventually.of_forall hdec)
  -- the first part
  have hfirst : ∀ j ∈ Finset.range q, |∫ σ, (φ (j + 1) σ - φ j σ) * a j σ * W q σ ∂μ| ≤ Real.exp C * L * κ := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [hmart' (j + 1) q hj' le_rfl _ (dinc j)]
    have i6 : Integrable (fun σ => |φ (j + 1) σ - φ j σ|) μ :=
      hint (op2 (fun s t => |s - t|) (hφ (j + 1)) (up (Nat.le_succ j) (hφ j)))
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono (hint (dependsOn_op (fun t => |t|) (op2 (fun s t => s * t) (dinc j) (hW (j + 1)))))
      (i6.const_mul (Real.exp C * L)) fun σ => ?_).trans ?_
    · change |(φ (j + 1) σ - φ j σ) * a j σ * W (j + 1) σ| ≤ Real.exp C * L * |φ (j + 1) σ - φ j σ|
      have ha0 : 0 ≤ a j σ := by rcases ha01 j σ with h | h <;> rw [ha, h]; exact zero_le_one
      rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_pos (hpos _ _)]
      have h1 : a j σ * W (j + 1) σ ≤ Real.exp C * L := by
        calc a j σ * W (j + 1) σ ≤ a j σ * (Real.exp C * W j σ) := mul_le_mul_of_nonneg_left (hstep j hj' σ) ha0
          _ = Real.exp C * (a j σ * W j σ) := by ring
          _ ≤ Real.exp C * L := mul_le_mul_of_nonneg_left (belowInd_mul_le hL1 hW0 j σ) (Real.exp_pos C).le
      calc |φ (j + 1) σ - φ j σ| * a j σ * W (j + 1) σ = |φ (j + 1) σ - φ j σ| * (a j σ * W (j + 1) σ) := by ring
        _ ≤ |φ (j + 1) σ - φ j σ| * (Real.exp C * L) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hκ j hj') (by positivity)
  -- the second part
  have hsecond : |∫ σ, W q σ * ∑ j ∈ Finset.range q, (φ (j + 1) σ - φ j σ) * (1 - a j σ) ∂μ| ≤
      2 * y * ((1 + C) * (q * δ) / (ρ - α)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have i7 : Integrable (fun σ => W q σ * (1 - a q σ)) μ := hint (op2 (fun s t => s * (1 - t)) (hW q) (hadep q))
    refine (integral_mono (hint (dependsOn_op (fun t => |t|) (op2 (fun s t => s * t) (hW q) dafter)))
      (i7.const_mul (2 * y)) fun σ => ?_).trans ?_
    · change |W q σ * ∑ j ∈ Finset.range q, (φ (j + 1) σ - φ j σ) * (1 - a j σ)| ≤ 2 * y * (W q σ * (1 - a q σ))
      rw [abs_mul, abs_of_pos (hpos _ _)]
      have h1 := abs_sum_after_le (fun j => a j σ) (fun j => φ j σ) q (fun j => ha01 j σ) (fun j => belowInd_succ_le L W j σ)
        fun j hj => hφy j hj σ
      calc _ ≤ W q σ * (2 * y * (1 - a q σ)) := mul_le_mul_of_nonneg_left h1 (hpos _ _).le
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hexc (by positivity)
  rw [hmain]
  refine (abs_add_le _ _).trans (add_le_add ?_ hsecond)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hfirst).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Reveal

end IsingParticleCounting
