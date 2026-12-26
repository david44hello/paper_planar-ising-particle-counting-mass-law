-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.LocalMix

@[expose] public section

/-!
# Exceptional pins on one or two rows: the statement
-/

namespace IsingParticleCounting

open MeasureTheory

/-- For pins `N` on at most two rows and a set `U` covered by `p` unit squares there is an event `B` of the pins, such that off `B` the
spins on `U` are nearly independent of all spins at distance at least `D`, and `B` is rare also with respect to squares of conditional
means `E[w | σ_{A₂}]`, if `w` depends on spins at distance at least `3 δ D` from the pins. -/
def PinEvents (C c δ u : ℝ) (R : ℕ) (μ : Measure Config) : Prop :=
  ∀ (p : ℕ) (U N : Finset Site) (t₁ t₂ : ℤ) (D : ℝ), CoveredBy R p (U : Set Site) → (∀ x ∈ N, x.2 = t₁ ∨ x.2 = t₂) → C * aU u p ≤ D →
    ∃ B : Set Config, DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (N : Set Site) ∧
      (∀ V : Finset Site, FarApart R D (U : Set Site) V → ∀ n : Config, n ∉ B → Gam μ N n U V ≤ C * Real.exp (-c * D)) ∧
      ∀ (A₂ A₀ : Finset Site) (w : Config → ℝ), DependsOn w (A₀ : Set Site) → FarApart R (3 * δ * D) (A₀ : Set Site) N →
        ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * cex μ A₂ σ w ^ 2 ∂μ ≤ C * Real.exp (-c * D) * ∫ σ, w σ ^ 2 ∂μ

/-- For the field `u` the exceptional pins on one or two rows are rare, at all large scales. -/
def RowPins (u : ℝ) : Prop := ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ R : ℕ in Filter.atTop, PinEvents C c δ u R (law u R)

end IsingParticleCounting
