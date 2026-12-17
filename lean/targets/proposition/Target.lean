import Mathlib.GroupTheory.Solvable

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
    ∀ H : Fin 5 → Subgroup G, (∀ i, Group.IsSolvable (H i)) →
      ∃ x : Fin 5 → G, ∀ g : G, (∀ i, x i * g * (x i)⁻¹ ∈ H i) → g = 1