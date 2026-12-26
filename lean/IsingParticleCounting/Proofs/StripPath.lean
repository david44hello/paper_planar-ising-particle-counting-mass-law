-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.StripLaw
public import IsingParticleCounting.Proofs.StripEnergy

@[expose] public section

/-!
# Long boxes and the stationary strip

Sums over chains of rows are matrix products. So the mean of a product of two functions of two rows in a long box with plus spins outside
tends to the same mean in the stationary Markov chain of the strip.
-/

namespace IsingParticleCounting

open LatticeGibbs Finset Filter Topology
open scoped Matrix

/-! ### Chains -/

section Paths
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sequence `a, p 0, …, p (m - 1), z, z, …`. -/
def pathSeq {m : ℕ} (a : α) (p : Fin m → α) (z : α) (t : ℕ) : α :=
  if t = 0 then a else if h : t - 1 < m then p ⟨t - 1, h⟩ else z

omit [Fintype α] [DecidableEq α] in
theorem pathSeq_cons {m : ℕ} (a b : α) (q : Fin m → α) (z : α) (t : ℕ) :
    pathSeq a (Fin.cons b q : Fin (m + 1) → α) z (t + 1) = pathSeq b q z t := by
  unfold pathSeq
  rw [ite_eq_right (Nat.succ_ne_zero t)]
  simp only [Nat.add_sub_cancel]
  rcases t with _ | t
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero t)]
    by_cases h : t < m
    · rw [dite_eq_left (show t + 1 < m + 1 by omega), dite_eq_left (show t + 1 - 1 < m by omega)]
      exact Fin.cons_succ (α := fun _ => α) b q ⟨t, h⟩
    · rw [dite_eq_right (show ¬ t + 1 < m + 1 by omega), dite_eq_right (show ¬ t + 1 - 1 < m by omega)]

/-- The product of transfer matrices with the factors `φ s, φ (s + 1), …` on the `m` rows in between. -/
noncomputable def pathOp (V : Matrix α α ℝ) (φ : ℕ → α → ℝ) : ℕ → ℕ → Matrix α α ℝ
  | 0, _ => V
  | m + 1, s => V * Matrix.diagonal (φ s) * pathOp V φ m (s + 1)

theorem sum_paths (V : Matrix α α ℝ) (φ : ℕ → α → ℝ) : ∀ (m s : ℕ) (a z : α),
    ∑ p : Fin m → α, (∏ t ∈ Finset.range (m + 1), V (pathSeq a p z t) (pathSeq a p z (t + 1))) * ∏ t : Fin m, φ (s + t) (p t) =
      pathOp V φ m s a z
  | 0, s, a, z => by simp [pathSeq, pathOp]
  | m + 1, s, a, z => by
    rw [pathOp, Matrix.mul_apply, ← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_diagonal, ← sum_paths V φ m (s + 1) b z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h0 : (Fin.consEquiv fun _ : Fin (m + 1) => α) (b, q) = (Fin.cons b q : Fin (m + 1) → α) := rfl
    rw [h0, Finset.prod_range_succ', Fin.prod_univ_succ]
    simp only [pathSeq_cons, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, add_zero]
    have h1 : pathSeq a (Fin.cons b q : Fin (m + 1) → α) z 0 = a := by simp [pathSeq]
    have h2 : pathSeq b q z 0 = b := by simp [pathSeq]
    have h3 : ∀ t : Fin m, φ (s + (t + 1)) (q t) = φ (s + 1 + t) (q t) := fun t => by rw [show s + ((t : ℕ) + 1) = s + 1 + t by ring]
    rw [h1, h2, Finset.prod_congr rfl fun t _ => h3 t]
    ring

theorem pathOp_split (V : Matrix α α ℝ) (φ : ℕ → α → ℝ) (m₂ : ℕ) : ∀ m₁ s : ℕ,
    pathOp V φ (m₁ + 1 + m₂) s = pathOp V φ m₁ s * Matrix.diagonal (φ (s + m₁)) * pathOp V φ m₂ (s + m₁ + 1)
  | 0, s => by rw [show 0 + 1 + m₂ = m₂ + 1 by ring, pathOp, pathOp, add_zero]
  | m₁ + 1, s => by
    rw [show m₁ + 1 + 1 + m₂ = (m₁ + 1 + m₂) + 1 by ring, pathOp, pathOp_split V φ m₂ m₁ (s + 1), pathOp,
      show s + 1 + m₁ = s + (m₁ + 1) by ring]
    simp only [Matrix.mul_assoc]

theorem pathOp_eq_pow (V : Matrix α α ℝ) (φ : ℕ → α → ℝ) : ∀ m s : ℕ, (∀ t, s ≤ t → t < s + m → φ t = fun _ => 1) →
    pathOp V φ m s = V ^ (m + 1)
  | 0, s, _ => by rw [pathOp, zero_add, pow_one]
  | m + 1, s, h => by
    rw [pathOp, h s le_rfl (by omega), pathOp_eq_pow V φ m (s + 1) fun t h1 h2 => h t (by omega) (by omega), Matrix.diagonal_one,
      mul_one, ← pow_succ']

theorem sum_paths_one (V : Matrix α α ℝ) (m : ℕ) (a z : α) :
    ∑ p : Fin m → α, ∏ t ∈ Finset.range (m + 1), V (pathSeq a p z t) (pathSeq a p z (t + 1)) = (V ^ (m + 1)) a z := by
  rw [← pathOp_eq_pow V (fun _ _ => 1) m 0 fun _ _ _ => rfl, ← sum_paths V (fun _ _ => 1) m 0 a z]
  simp

/-- Two functions of two different rows. -/
theorem sum_paths_two (V : Matrix α α ℝ) (f g : α → ℝ) (i n j : ℕ) (hn : 1 ≤ n) (a z : α) (hi : i < i + n + 1 + j)
    (hk : i + n < i + n + 1 + j) :
    ∑ p : Fin (i + n + 1 + j) → α, (∏ t ∈ Finset.range (i + n + 1 + j + 1), V (pathSeq a p z t) (pathSeq a p z (t + 1))) *
        (f (p ⟨i, hi⟩) * g (p ⟨i + n, hk⟩)) =
      (V ^ (i + 1) * (Matrix.diagonal f * V ^ n * Matrix.diagonal g) * V ^ (j + 1)) a z := by
  set φ : ℕ → α → ℝ := fun t => if t = i then f else if t = i + n then g else fun _ => 1 with hφ
  have hφi : φ i = f := by simp [hφ]
  have hφk : φ (i + n) = g := by
    simp only [hφ, show i + n ≠ i by omega, ite_true, ite_false]
  have hφo : ∀ t, t ≠ i → t ≠ i + n → φ t = fun _ => 1 := fun t h1 h2 => by simp [hφ, h1, h2]
  have h1 : pathOp V φ (i + n + 1 + j) 0 = V ^ (i + 1) * (Matrix.diagonal f * V ^ n * Matrix.diagonal g) * V ^ (j + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pathOp_split V φ j (i + (k + 1)) 0, show i + (k + 1) = i + 1 + k by ring, pathOp_split V φ k i 0, zero_add, zero_add, hφi,
      show i + 1 + k = i + (k + 1) by ring, hφk, pathOp_eq_pow V φ i 0 fun t _ h2 => hφo t (by omega) (by omega),
      pathOp_eq_pow V φ k (i + 1) fun t h1 h2 => hφo t (by omega) (by omega),
      pathOp_eq_pow V φ j _ fun t h1 h2 => hφo t (by omega) (by omega)]
    simp only [Matrix.mul_assoc]
  rw [← h1, ← sum_paths V φ _ 0 a z]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hne : (⟨i, hi⟩ : Fin (i + n + 1 + j)) ≠ ⟨i + n, hk⟩ := fun hc => by have := congrArg Fin.val hc; simp only at this; omega
  rw [← Finset.prod_subset (Finset.subset_univ {⟨i, hi⟩, ⟨i + n, hk⟩}), Finset.prod_pair hne]
  · simp only [zero_add, hφi, hφk]
  · intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    rw [zero_add, hφo t (fun hc => ht.1 (Fin.ext hc)) (fun hc => ht.2 (Fin.ext hc))]

end Paths

/-! ### Means in a rectangle -/

theorem site_mem_rect (a b : ℤ) {N m : ℕ} (j : Fin N) (t : Fin m) : ((a + ((j : ℕ) : ℤ), b + ((t : ℕ) : ℤ)) : Site) ∈ rect a b N m := by
  have h1 := j.2
  have h2 := t.2
  simp only [mem_rect]
  omega

/-- The assignments in a rectangle, row by row. -/
def rectEquiv (a b : ℤ) (N m : ℕ) : (rect a b N m → Bool) ≃ (Fin m → Fin N → Bool) where
  toFun σ t j := σ ⟨(a + (j : ℕ), b + (t : ℕ)), site_mem_rect a b j t⟩
  invFun p x := p ⟨(x.1.2 - b).toNat, by have := mem_rect.1 x.2; omega⟩ ⟨(x.1.1 - a).toNat, by have := mem_rect.1 x.2; omega⟩
  left_inv σ := by
    funext x
    have hx := mem_rect.1 x.2
    dsimp only
    congr 1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only; omega
    · dsimp only; omega
  right_inv p := by
    funext t j
    refine congrArg₂ p (Fin.ext ?_) (Fin.ext ?_)
    · simp
    · simp

theorem rowPiece_extend (a b : ℤ) (N m : ℕ) (σ : rect a b N m → Bool) (t : ℕ) (ht : t ≤ m + 1) :
    rowPiece a N (b - 1 + (t : ℕ)) (LatticeGibbs.extend (rect a b N m) σ) =
      pathSeq (fun _ => true) (rectEquiv a b N m σ) (fun _ => true) t := by
  funext j
  unfold rowPiece pathSeq
  by_cases h0 : t = 0
  · subst h0
    rw [ite_eq_left rfl, LatticeGibbs.extend, dite_eq_right]
    intro hc
    have := (mem_rect.1 hc).2.1
    simp only [Nat.cast_zero] at this
    omega
  · rw [ite_eq_right h0]
    by_cases h1 : t - 1 < m
    · rw [dite_eq_left h1, LatticeGibbs.extend, dite_eq_left (show ((a + ((j : ℕ) : ℤ), b - 1 + (t : ℤ)) : Site) ∈ rect a b N m by
        have := j.2; simp only [mem_rect]; omega)]
      simp only [rectEquiv, Equiv.coe_fn_mk]
      congr 2
      refine Prod.ext rfl ?_
      dsimp only; omega
    · rw [dite_eq_right h1, LatticeGibbs.extend, dite_eq_right]
      intro hc
      have := (mem_rect.1 hc).2.2
      dsimp only at this
      omega

theorem rowPiece_extend' (a b : ℤ) (N m : ℕ) (σ : rect a b N m → Bool) (t : Fin m) :
    rowPiece a N (b + (t : ℕ)) (LatticeGibbs.extend (rect a b N m) σ) = rectEquiv a b N m σ t := by
  have h := rowPiece_extend a b N m σ (t + 1) (by omega)
  rw [show b - 1 + (((t : ℕ) + 1 : ℕ) : ℤ) = b + (t : ℕ) by push_cast; ring] at h
  rw [h]
  unfold pathSeq
  rw [ite_eq_right (Nat.succ_ne_zero _), dite_eq_left (show (t : ℕ) + 1 - 1 < m by omega)]
  rfl

/-- **The mean of a product of functions of two rows in a rectangle with plus spins outside**, as a quotient of matrix elements. -/
theorem boxMean_rect (β h : ℝ) (a b : ℤ) {N : ℕ} (hN : 1 ≤ N) (f g : (Fin N → Bool) → ℝ) (i n j : ℕ) (hn : 1 ≤ n) :
    boxMean (nnCoupling β) .plus (fun _ => h) (rect a b N (i + n + 1 + j))
        (fun σ => f (rowPiece a N (b + (i : ℕ)) σ) * g (rowPiece a N (b + ((i + n : ℕ) : ℤ)) σ)) =
      (stripMatrix N β h ^ (i + 1) * (Matrix.diagonal f * stripMatrix N β h ^ n * Matrix.diagonal g) *
          stripMatrix N β h ^ (j + 1)) (fun _ => true) (fun _ => true) /
        (stripMatrix N β h ^ (i + n + 1 + j + 1)) (fun _ => true) (fun _ => true) := by
  classical
  have hw : ∀ σ, weight (boxJ (nnCoupling β) (rect a b N (i + n + 1 + j)))
      (boxField (nnCoupling β) .plus (fun _ => h) (rect a b N (i + n + 1 + j))) σ =
      Real.exp (-stripRowEnergy N β h fun _ => true) * ∏ t ∈ Finset.range (i + n + 1 + j + 1), stripMatrix N β h
        (pathSeq (fun _ => true) (rectEquiv a b N _ σ) (fun _ => true) t)
        (pathSeq (fun _ => true) (rectEquiv a b N _ σ) (fun _ => true) (t + 1)) := by
    intro σ
    rw [weight_rect β h a b hN (by omega) σ]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [rowPiece_extend a b N _ σ t (by omega), rowPiece_extend a b N _ σ (t + 1) (by omega)]
  have hZ : partitionFn (boxJ (nnCoupling β) (rect a b N (i + n + 1 + j)))
      (boxField (nnCoupling β) .plus (fun _ => h) (rect a b N (i + n + 1 + j))) =
      Real.exp (-stripRowEnergy N β h fun _ => true) * (stripMatrix N β h ^ (i + n + 1 + j + 1)) (fun _ => true) (fun _ => true) := by
    rw [partitionFn, Finset.sum_congr rfl fun σ _ => hw σ, ← Finset.mul_sum, ← sum_paths_one]
    congr 1
    exact (rectEquiv a b N (i + n + 1 + j)).sum_comp fun p => ∏ t ∈ Finset.range (i + n + 1 + j + 1),
      stripMatrix N β h (pathSeq (fun _ => true) p (fun _ => true) t) (pathSeq (fun _ => true) p (fun _ => true) (t + 1))
  have hE : ∑ σ, weight (boxJ (nnCoupling β) (rect a b N (i + n + 1 + j)))
      (boxField (nnCoupling β) .plus (fun _ => h) (rect a b N (i + n + 1 + j))) σ *
        (f (rowPiece a N (b + (i : ℕ)) (LatticeGibbs.extend (rect a b N (i + n + 1 + j)) σ)) *
          g (rowPiece a N (b + ((i + n : ℕ) : ℤ)) (LatticeGibbs.extend (rect a b N (i + n + 1 + j)) σ))) =
      Real.exp (-stripRowEnergy N β h fun _ => true) *
        (stripMatrix N β h ^ (i + 1) * (Matrix.diagonal f * stripMatrix N β h ^ n * Matrix.diagonal g) *
          stripMatrix N β h ^ (j + 1)) (fun _ => true) (fun _ => true) := by
    rw [← sum_paths_two (stripMatrix N β h) f g i n j hn _ _ (by omega) (by omega), Finset.mul_sum,
      ← (rectEquiv a b N (i + n + 1 + j)).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hw, rowPiece_extend' a b N _ σ ⟨i, by omega⟩, rowPiece_extend' a b N _ σ ⟨i + n, by omega⟩, mul_assoc]
  rw [boxMean, gibbsMean, hZ, hE, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end IsingParticleCounting

/-! ### Powers of a positive transfer matrix -/

namespace TransferGap.Strip

open Filter Topology
open scoped Matrix

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype ι] (s : Strip α ι)

theorem P_pow_apply (n : ℕ) (a b : α) :
    (s.P ^ n) a b = (s.V ^ n) a b * s.w b / (s.eigenvalue topEigIdx ^ n * s.w a) := by
  induction n generalizing b with
  | zero =>
    by_cases hab : a = b
    · subst hab
      simp [div_self (s.w_ne_zero a)]
    · simp [Matrix.one_apply_ne hab]
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, s.P_apply]
    have h1 := s.w_ne_zero a
    have h2 := s.w_ne_zero c
    have h3 := s.top_pos.ne'
    field_simp
    ring

theorem tendsto_P_pow (a b : α) : Tendsto (fun n : ℕ => (s.P ^ n) a b) atTop (𝓝 (s.π b)) := by
  have h1 : ∀ n : ℕ, s.rowCov (Pi.single a 1) (Pi.single b 1) n = s.π a * ((s.P ^ n) a b - s.π b) := by
    intro n
    simp only [rowCov, Matrix.mulVec_single_one, Pi.single_apply, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.col_apply]
    ring
  have h2 : Tendsto (fun n : ℕ => s.π a * ((s.P ^ n) a b - s.π b)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) s.norm_centered_lt_one).const_mul
      (‖s.embed (Pi.single a 1)‖ * ‖s.embed (Pi.single b 1)‖) |>.trans (by rw [mul_zero]))
    rw [Real.norm_eq_abs, ← h1]
    exact s.rowCov_mixed _ _ n
  have h3 := (h2.const_mul (s.π a)⁻¹).add_const (s.π b)
  rw [mul_zero, zero_add] at h3
  refine h3.congr fun n => ?_
  rw [inv_mul_cancel_left₀ (s.π_pos a).ne', sub_add_cancel]

theorem tendsto_V_pow (a b : α) :
    Tendsto (fun n : ℕ => (s.V ^ n) a b / s.eigenvalue topEigIdx ^ n) atTop (𝓝 (s.w a * s.w b)) := by
  have h1 := (s.tendsto_P_pow a b).mul_const (s.w a / s.w b)
  have h2 : s.π b * (s.w a / s.w b) = s.w a * s.w b := by
    rw [π]; have := s.w_ne_zero b; field_simp
  rw [h2] at h1
  refine h1.congr fun n => ?_
  rw [s.P_pow_apply]
  have h3 := s.w_ne_zero a
  have h4 := s.w_ne_zero b
  have h5 := (pow_pos s.top_pos n).ne'
  field_simp

/-- **The two-row mean of the stationary chain** is the limit of the means in long pieces. -/
theorem tendsto_two_rows (f g : α → ℝ) (n : ℕ) (p q : α) :
    Tendsto (fun M : ℕ => (s.V ^ (M + 1) * (Matrix.diagonal f * s.V ^ n * Matrix.diagonal g) * s.V ^ (M + 1)) p q /
      (s.V ^ (M + n + 1 + M + 1)) p q) atTop (𝓝 (∑ a, s.π a * f a * ((s.P ^ n) *ᵥ g) a)) := by
  set lam := s.eigenvalue topEigIdx with hlam
  have hl : 0 < lam := s.top_pos
  have hpq : 0 < s.w p * s.w q := s.top_same_sign p q
  have hN : Tendsto (fun M : ℕ => ∑ b, ∑ a, (s.V ^ (M + 1)) p a / lam ^ (M + 1) * (f a * (s.V ^ n) a b * g b) *
      ((s.V ^ (M + 1)) b q / lam ^ (M + 1))) atTop
      (𝓝 (∑ b, ∑ a, s.w p * s.w a * (f a * (s.V ^ n) a b * g b) * (s.w b * s.w q))) := by
    refine tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun a _ => ?_
    exact ((((tendsto_add_atTop_iff_nat 1).2 (s.tendsto_V_pow p a))).mul_const _).mul ((tendsto_add_atTop_iff_nat 1).2 (s.tendsto_V_pow b q))
  have hD : Tendsto (fun M : ℕ => (s.V ^ (M + n + 1 + M + 1)) p q / lam ^ (M + n + 1 + M + 1)) atTop (𝓝 (s.w p * s.w q)) := by
    refine (s.tendsto_V_pow p q).comp (tendsto_atTop_mono (fun M => ?_) tendsto_id)
    simp only [id]; omega
  have hlim := (hN.div hD hpq.ne').mul_const (lam ^ n)⁻¹
  have hval : (∑ b, ∑ a, s.w p * s.w a * (f a * (s.V ^ n) a b * g b) * (s.w b * s.w q)) / (s.w p * s.w q) * (lam ^ n)⁻¹ =
      ∑ a, s.π a * f a * ((s.P ^ n) *ᵥ g) a := by
    rw [Finset.sum_comm, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [s.P_pow_apply, π, ← hlam]
    have h1 := s.w_ne_zero a
    have h2 := s.w_ne_zero p
    have h3 := s.w_ne_zero q
    have h4 := (pow_pos hl n).ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr fun M => ?_
  have hnum : (s.V ^ (M + 1) * (Matrix.diagonal f * s.V ^ n * Matrix.diagonal g) * s.V ^ (M + 1)) p q =
      lam ^ (M + 1) * lam ^ (M + 1) * ∑ b, ∑ a, (s.V ^ (M + 1)) p a / lam ^ (M + 1) * (f a * (s.V ^ n) a b * g b) *
        ((s.V ^ (M + 1)) b q / lam ^ (M + 1)) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h4 := (pow_pos hl (M + 1)).ne'
    field_simp
  rw [hnum, Pi.div_apply]
  generalize (∑ b, ∑ a, (s.V ^ (M + 1)) p a / lam ^ (M + 1) * (f a * (s.V ^ n) a b * g b) * ((s.V ^ (M + 1)) b q / lam ^ (M + 1))) = X
  generalize (s.V ^ (M + n + 1 + M + 1)) p q = Y
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  rw [show M + n + 1 + M + 1 = (M + 1) + (M + 1) + n by ring, pow_add lam, pow_add lam, ← mul_assoc,
    mul_assoc _ (lam ^ n), mul_inv_cancel₀ (pow_pos hl n).ne', mul_one]
  ring

end TransferGap.Strip
