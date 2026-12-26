-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FKGAssociation

@[expose] public section

/-!
# The cross ratio of two finite sets of spins

`Gam μ N n B V` is the logarithm of the cross ratio of constant signs on `B` and `V`. It bounds the
logarithm of every cross ratio of assignments on `B` and `V`, it is nonnegative, symmetric and
increasing in both sets, and it controls the density of the joint conditional law on `B ∪ V`
with respect to the product of its marginals.
-/

open MeasureTheory

namespace IsingParticleCounting

variable {S : Type*} [DecidableEq S]

namespace FKGLaw

variable {μ : Measure (S → Bool)}

/-- The lattice condition for assignments that are composed from `B` and the rest. -/
theorem cpr_piecewise_super (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (A B : Finset S)
    (ξ ξ' ζ ζ' : S → Bool) :
    cpr μ N n A (B.piecewise ξ ζ) * cpr μ N n A (B.piecewise ξ' ζ') ≤
      cpr μ N n A (B.piecewise (ξ ⊓ ξ') (ζ ⊓ ζ')) *
        cpr μ N n A (B.piecewise (ξ ⊔ ξ') (ζ ⊔ ζ')) := by
  have hi : B.piecewise ξ ζ ⊓ B.piecewise ξ' ζ' = B.piecewise (ξ ⊓ ξ') (ζ ⊓ ζ') := by
    funext x; by_cases hx : x ∈ B <;> simp [hx]
  have hs : B.piecewise ξ ζ ⊔ B.piecewise ξ' ζ' = B.piecewise (ξ ⊔ ξ') (ζ ⊔ ζ') := by
    funext x; by_cases hx : x ∈ B <;> simp [hx]
  rw [← hi, ← hs]
  exact h.cpr_super N n A _ _

/-- `Gam` as a sum of logarithms. -/
theorem Gam_eq (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B V : Finset S) :
    Gam μ N n B V =
      Real.log (cpr μ N n (B ∪ V) (two B true true)) +
        Real.log (cpr μ N n (B ∪ V) (two B false false)) -
      (Real.log (cpr μ N n (B ∪ V) (two B true false)) +
        Real.log (cpr μ N n (B ∪ V) (two B false true))) := by
  have hp := h.cpr_pos N n (B ∪ V)
  rw [Gam, Real.log_div (mul_pos (hp _) (hp _)).ne' (mul_pos (hp _) (hp _)).ne',
    Real.log_mul (hp _).ne' (hp _).ne', Real.log_mul (hp _).ne' (hp _).ne']

/-- Every cross ratio of assignments on `B` and `V` is at most `exp Gam`, in logarithmic form. -/
theorem log_cross_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B V : Finset S)
    (ξ ξ' ζ ζ' : S → Bool) :
    Real.log (cpr μ N n (B ∪ V) (B.piecewise ξ ζ)) +
      Real.log (cpr μ N n (B ∪ V) (B.piecewise ξ' ζ')) -
      (Real.log (cpr μ N n (B ∪ V) (B.piecewise ξ ζ')) +
        Real.log (cpr μ N n (B ∪ V) (B.piecewise ξ' ζ))) ≤ Gam μ N n B V := by
  have hp := h.cpr_pos N n (B ∪ V)
  have key : ∀ ξ ξ' ζ ζ' : S → Bool,
      Real.log (cpr μ N n (B ∪ V) (B.piecewise ξ ζ)) +
        Real.log (cpr μ N n (B ∪ V) (B.piecewise ξ' ζ')) ≤
      Real.log (cpr μ N n (B ∪ V) (B.piecewise (ξ ⊓ ξ') (ζ ⊓ ζ'))) +
        Real.log (cpr μ N n (B ∪ V) (B.piecewise (ξ ⊔ ξ') (ζ ⊔ ζ'))) := by
    intro ξ ξ' ζ ζ'
    rw [← Real.log_mul (hp _).ne' (hp _).ne', ← Real.log_mul (hp _).ne' (hp _).ne']
    exact Real.log_le_log (mul_pos (hp _) (hp _)) (h.cpr_piecewise_super N n _ B ξ ξ' ζ ζ')
  have it : ∀ χ : S → Bool, χ ⊓ (fun _ => true) = χ := fun χ => by funext x; simp
  have ti : ∀ χ : S → Bool, (fun _ => true) ⊓ χ = χ := fun χ => by funext x; simp
  have st : ∀ χ : S → Bool, χ ⊔ (fun _ => true) = fun _ => true := fun χ => by funext x; simp
  have ts : ∀ χ : S → Bool, (fun _ => true) ⊔ χ = fun _ => true := fun χ => by funext x; simp
  have if' : ∀ χ : S → Bool, χ ⊓ (fun _ => false) = fun _ => false := fun χ => by funext x; simp
  have fi : ∀ χ : S → Bool, (fun _ => false) ⊓ χ = fun _ => false := fun χ => by funext x; simp
  have sf : ∀ χ : S → Bool, χ ⊔ (fun _ => false) = χ := fun χ => by funext x; simp
  have fs : ∀ χ : S → Bool, (fun _ => false) ⊔ χ = χ := fun χ => by funext x; simp
  have k1 := key ξ (fun _ => true) ζ (fun _ => false)
  have k2 := key ξ' (fun _ => false) ζ' (fun _ => true)
  have k3 := key (fun _ => true) ξ' ζ (fun _ => true)
  have k4 := key ξ (fun _ => false) (fun _ => false) ζ'
  simp only [it, ti, st, ts, if', fi, sf, fs] at k1 k2 k3 k4
  rw [h.Gam_eq]
  simp only [two]
  linarith

/-- **Cross ratios**: the logarithm of every cross ratio of assignments on `B` and `V` is bounded by
`Gam`. -/
theorem abs_log_cross_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B V : Finset S)
    (ξ ξ' ζ ζ' : S → Bool) :
    |Real.log (cpr μ N n (B ∪ V) (B.piecewise ξ ζ) * cpr μ N n (B ∪ V) (B.piecewise ξ' ζ') /
      (cpr μ N n (B ∪ V) (B.piecewise ξ ζ') * cpr μ N n (B ∪ V) (B.piecewise ξ' ζ)))| ≤
      Gam μ N n B V := by
  have hp := h.cpr_pos N n (B ∪ V)
  rw [Real.log_div (mul_pos (hp _) (hp _)).ne' (mul_pos (hp _) (hp _)).ne',
    Real.log_mul (hp _).ne' (hp _).ne', Real.log_mul (hp _).ne' (hp _).ne', abs_le]
  have h1 := h.log_cross_le N n B V ξ ξ' ζ ζ'
  have h2 := h.log_cross_le N n B V ξ ξ' ζ' ζ
  constructor <;> linarith

/-- The multiplicative form of the bound for cross ratios. -/
theorem cross_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B V : Finset S)
    (ξ ξ' ζ ζ' : S → Bool) :
    cpr μ N n (B ∪ V) (B.piecewise ξ ζ) * cpr μ N n (B ∪ V) (B.piecewise ξ' ζ') ≤
      Real.exp (Gam μ N n B V) *
        (cpr μ N n (B ∪ V) (B.piecewise ξ ζ') * cpr μ N n (B ∪ V) (B.piecewise ξ' ζ)) := by
  have hp := h.cpr_pos N n (B ∪ V)
  have h1 := h.log_cross_le N n B V ξ ξ' ζ ζ'
  rw [← Real.log_mul (hp _).ne' (hp _).ne', ← Real.log_mul (hp _).ne' (hp _).ne',
    ← Real.log_div (mul_pos (hp _) (hp _)).ne' (mul_pos (hp _) (hp _)).ne',
    Real.log_le_iff_le_exp (div_pos (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))),
    div_le_iff₀ (mul_pos (hp _) (hp _))] at h1
  exact h1

theorem Gam_nonneg (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B V : Finset S) :
    0 ≤ Gam μ N n B V :=
  (abs_nonneg _).trans (h.abs_log_cross_le N n B V n n n n)

end FKGLaw

theorem two_comm {B V : Finset S} (hBV : Disjoint B V) (b c : Bool) :
    ∀ x ∈ B ∪ V, two B b c x = two V c b x := by
  intro x hx
  by_cases hB : x ∈ B
  · simp [two, hB, Finset.disjoint_left.1 hBV hB]
  · simp [two, hB, (Finset.mem_union.1 hx).resolve_left hB]

theorem Gam_comm (μ : Measure (S → Bool)) (N : Finset S) (n : S → Bool) {B V : Finset S}
    (hBV : Disjoint B V) : Gam μ N n B V = Gam μ N n V B := by
  have e : ∀ b c, cpr μ N n (B ∪ V) (two B b c) = cpr μ N n (V ∪ B) (two V c b) := by
    intro b c
    rw [Finset.union_comm V B]
    exact cpr_congr μ (fun _ _ => rfl) fun x hx _ => two_comm hBV b c x hx
  rw [Gam, Gam, e, e, e, e, mul_comm (cpr μ N n (V ∪ B) (two V false true))]

/-- `Gam` depends on the given spins on `N` only. -/
theorem Gam_congr_left (μ : Measure (S → Bool)) {N : Finset S} {n n' : S → Bool}
    (hn : ∀ x ∈ N, n x = n' x) (B V : Finset S) : Gam μ N n B V = Gam μ N n' B V := by
  have e : ∀ ξ, cpr μ N n (B ∪ V) ξ = cpr μ N n' (B ∪ V) ξ := fun ξ =>
    cpr_congr μ hn fun _ _ _ => rfl
  simp only [Gam, e]

namespace FKGLaw

variable {μ : Measure (S → Bool)}

/-- `Gam` increases with the first set. -/
theorem Gam_mono_left (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B B' V : Finset S}
    (hBV : Disjoint B' V) (hB : B ⊆ B') : Gam μ N n B V ≤ Gam μ N n B' V := by
  -- the probability of `b` on the rest of `B'`, given `b` on `B` and `c` on `V`
  let r : Bool → Bool → ℝ := fun b c =>
    cpr μ (N ∪ (B ∪ V)) (N.piecewise n (two B b c)) B' fun _ => b
  have hr : ∀ b c, 0 < r b c := fun b c => h.cpr_pos _ _ _ _
  have e : ∀ b c, cpr μ N n (B' ∪ V) (two B' b c) = cpr μ N n (B ∪ V) (two B b c) * r b c := by
    intro b c
    have hu : B' ∪ V = (B ∪ V) ∪ B' := by
      ext x; simp only [Finset.mem_union]
      have := @hB x
      tauto
    have hc : ∀ x ∈ B ∪ V, two B' b c x = two B b c x := by
      intro x hx
      by_cases hxB : x ∈ B
      · simp [two, hxB, hB hxB]
      · have hxV := (Finset.mem_union.1 hx).resolve_left hxB
        simp [two, hxB, Finset.disjoint_right.1 hBV hxV]
    rw [hu, h.cpr_union, cpr_congr μ (fun _ _ => rfl) fun x hx _ => hc x hx]
    congr 1
    refine cpr_congr μ (fun x hx => ?_) fun x hx _ => by simp [two, hx]
    by_cases hN : x ∈ N
    · simp [hN]
    · simpa [hN] using hc x ((Finset.mem_union.1 hx).resolve_left hN)
  have mono : ∀ b, ∀ x ∈ N ∪ (B ∪ V),
      N.piecewise n (two B b false) x ≤ N.piecewise n (two B b true) x := by
    intro b x _
    by_cases hN : x ∈ N <;> by_cases hxB : x ∈ B <;> simp [two, hN, hxB]
  have h1 : r true false ≤ r true true := h.cpr_true_mono (mono true) B'
  have h2 : r false true ≤ r false false := h.cpr_false_anti (mono false) B'
  have hp := h.cpr_pos N n (B ∪ V)
  have l1 := Real.log_le_log (hr _ _) h1
  have l2 := Real.log_le_log (hr _ _) h2
  rw [h.Gam_eq, h.Gam_eq, e, e, e, e]
  simp only [Real.log_mul (hp _).ne' (hr _ _).ne']
  linarith

/-- `Gam` increases with the second set. -/
theorem Gam_mono_right (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V V' : Finset S}
    (hBV : Disjoint B V') (hV : V ⊆ V') : Gam μ N n B V ≤ Gam μ N n B V' := by
  rw [Gam_comm μ N n (Finset.disjoint_of_subset_right hV hBV), Gam_comm μ N n hBV]
  exact h.Gam_mono_left N n hBV.symm hV

/-- **Monotonicity** of `Gam` in both sets. -/
theorem Gam_mono (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B B' V V' : Finset S}
    (hBV : Disjoint B' V') (hB : B ⊆ B') (hV : V ⊆ V') : Gam μ N n B V ≤ Gam μ N n B' V' :=
  (h.Gam_mono_left N n (Finset.disjoint_of_subset_right hV hBV) hB).trans
    (h.Gam_mono_right N n hBV hV)

/-- Every joint conditional probability is comparable with the product of its marginals. -/
theorem density_bounds (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S}
    (hBV : Disjoint B V) (ξ ζ : S → Bool) :
    Real.exp (-Gam μ N n B V) * (cpr μ N n B ξ * cpr μ N n V ζ) ≤
        cpr μ N n (B ∪ V) (B.piecewise ξ ζ) ∧
      cpr μ N n (B ∪ V) (B.piecewise ξ ζ) ≤
        Real.exp (Gam μ N n B V) * (cpr μ N n B ξ * cpr μ N n V ζ) := by
  set q : (S → Bool) → (S → Bool) → ℝ := fun ξ ζ => cpr μ N n (B ∪ V) (B.piecewise ξ ζ) with hq
  set I := asg (B \ (N ∪ V))
  set J := asg (V \ (N ∪ B))
  have hB : ∀ χ, cpr μ N n B χ = ∑ ζ' ∈ J, q χ ζ' := fun χ => h.cpr_eq_sum N n B V χ
  have hV : cpr μ N n V ζ = ∑ ξ' ∈ I, q ξ' ζ := by
    rw [h.cpr_eq_sum N n V B ζ, Finset.union_comm V B]
    refine Finset.sum_congr rfl fun χ _ => cpr_congr μ (fun _ _ => rfl) fun x hx _ => ?_
    by_cases hxB : x ∈ B
    · simp [hxB, Finset.disjoint_left.1 hBV hxB]
    · simp [hxB, (Finset.mem_union.1 hx).resolve_left hxB]
  have hsum : ∑ ξ' ∈ I, ∑ ζ' ∈ J, q ξ' ζ' = 1 := by
    simp only [← hB]
    have : B \ (N ∪ V) = B \ N := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, Finset.disjoint_left.1 hBV hx.1⟩⟩
    simp only [I, this]
    exact h.sum_cpr N n B
  have hprod : cpr μ N n B ξ * cpr μ N n V ζ = ∑ ξ' ∈ I, ∑ ζ' ∈ J, q ξ ζ' * q ξ' ζ := by
    rw [hB, hV, mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hone : q ξ ζ = ∑ ξ' ∈ I, ∑ ζ' ∈ J, q ξ ζ * q ξ' ζ' := by
    simp only [← Finset.mul_sum, hsum, mul_one]
  change _ ≤ q ξ ζ ∧ q ξ ζ ≤ _
  constructor
  · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), hprod, hone]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun ξ' _ => Finset.sum_le_sum fun ζ' _ => h.cross_le N n B V ξ ξ' ζ' ζ
  · rw [hprod, hone]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun ξ' _ => Finset.sum_le_sum fun ζ' _ => h.cross_le N n B V ξ ξ' ζ ζ'

end FKGLaw

end IsingParticleCounting
