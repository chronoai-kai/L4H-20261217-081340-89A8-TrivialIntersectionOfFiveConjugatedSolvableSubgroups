-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace SolvablePowerIntersection

open Subgroup

variable {G : Type*} [Group G] [Finite G]

def conjugatedAt (H : Subgroup G) (x : G) : Subgroup G :=
  H.comap (MulAut.conj x).toMonoidHom

omit [Finite G] in
theorem solvable_normal_core_is_trivial (H : Subgroup G)
    (radical : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (solvable : Group.IsSolvable H) : H.normalCore = ⊥ := by
  let : Group.IsSolvable H := solvable
  apply radical H.normalCore (normalCore_normal H)
  exact Group.isSolvable_of_isSolvable_injective
    (f := inclusion (normalCore_le H)) (inclusion_injective _)

theorem shrink_intersection (K H : Subgroup G) (nontrivial : K ≠ ⊥)
    (trivialCore : H.normalCore = ⊥) :
    ∃ x : G, 2 * Nat.card (conjugatedAt H x ⊓ K : Subgroup G) ≤ Nat.card K := by
  classical
  have existsOutside : ∃ g ∈ K, g ≠ (1 : G) := by
    by_contra! none
    apply nontrivial
    apply le_antisymm _ bot_le
    intro g hg
    simpa using none g hg
  obtain ⟨g, inK, ng⟩ := existsOutside
  have escapes : ∃ x : G, g ∉ conjugatedAt H x := by
    by_contra! stuck
    have core : g ∈ H.normalCore := stuck
    exact ng (by simpa [trivialCore] using core)
  obtain ⟨x, outside⟩ := escapes
  have proper : ¬ K ≤ conjugatedAt H x := fun le => outside (le inK)
  have indexBound : 2 ≤ (conjugatedAt H x).relIndex K := by
    have nonzero : (conjugatedAt H x).relIndex K ≠ 0 :=
      index_ne_zero_of_finite (H := (conjugatedAt H x).subgroupOf K)
    have notOne := mt relIndex_eq_one.mp proper
    omega
  refine ⟨x, ?_⟩
  calc
    _ ≤ (conjugatedAt H x).relIndex K * Nat.card (conjugatedAt H x ⊓ K : Subgroup G) :=
      Nat.mul_le_mul_right _ indexBound
    _ = _ := relIndex_mul_card _ _

theorem choose_conjugates_of_small_initial_intersection (n : ℕ) (K : Subgroup G)
    (H : Fin n → Subgroup G) (trivialCore : ∀ i, (H i).normalCore = ⊥)
    (size : Nat.card K < 2 ^ (n + 1)) :
    ∃ x : Fin n → G, ∀ g ∈ K, (∀ i, x i * g * (x i)⁻¹ ∈ H i) → g = 1 := by
  induction n generalizing K with
  | zero =>
    refine ⟨Fin.elim0, fun g inK _ => ?_⟩
    have cardPositive : 0 < Nat.card K := Nat.card_pos
    have cardOne : Nat.card K = 1 := by norm_num at size; omega
    have eqBot := Subgroup.card_eq_one.mp cardOne
    simpa [eqBot] using inK
  | succ n ih =>
    by_cases hK : K = ⊥
    · exact ⟨fun _ => 1, fun g hg _ => by simpa [hK] using hg⟩
    obtain ⟨first, smaller⟩ := shrink_intersection K (H 0) hK (trivialCore 0)
    let K' := conjugatedAt (H 0) first ⊓ K
    have small' : Nat.card K' < 2 ^ (n + 1) := by
      change 2 * Nat.card K' ≤ Nat.card K at smaller
      rw [pow_succ 2 (n + 1)] at size
      omega
    obtain ⟨rest, finished⟩ := ih K' (H ∘ Fin.succ) (fun i => trivialCore i.succ) small'
    refine ⟨Fin.cons first rest, fun g inK all => finished g ?_ ?_⟩
    · exact ⟨by simpa [conjugatedAt, MulAut.conj_apply] using all 0, inK⟩
    · intro i
      simpa using all i.succ

/-- A nonidentity factorial power can force a drop of a prescribed relative index. -/
theorem shrink_intersection_by_power (K H : Subgroup G) (trivialCore : H.normalCore = ⊥)
    (m : ℕ) {g : G} (hg : g ∈ K) (power : g ^ m.factorial ≠ 1) :
    ∃ x : G, (m + 1) * Nat.card (conjugatedAt H x ⊓ K : Subgroup G) ≤ Nat.card K := by
  have escapes : ∃ x : G, g ^ m.factorial ∉ conjugatedAt H x := by
    by_contra! stuck
    have core : g ^ m.factorial ∈ H.normalCore := stuck
    exact power (by simpa [trivialCore] using core)
  obtain ⟨x, outside⟩ := escapes
  let L := conjugatedAt H x
  have nonzero : L.relIndex K ≠ 0 := index_ne_zero_of_finite (H := L.subgroupOf K)
  have indexBound : m + 1 ≤ L.relIndex K := by
    by_contra! small
    have existsIn := pow_mem_of_relIndex_ne_zero_of_dvd (H := L) nonzero hg
      (n := m.factorial) (fun k positive leIndex =>
        Nat.dvd_factorial positive (leIndex.trans (Nat.le_of_lt_succ small)))
    exact outside existsIn.1
  refine ⟨x, ?_⟩
  calc
    _ ≤ L.relIndex K * Nat.card (L ⊓ K : Subgroup G) :=
      Nat.mul_le_mul_right _ indexBound
    _ = _ := relIndex_mul_card _ _

/-- The earlier small-order criterion or one larger drop suffices for five subgroups. -/
theorem five_conjugates_of_power_bound
    (radical : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (H : Fin 5 → Subgroup G) (solvable : ∀ i, Group.IsSolvable (H i))
    (bound : Nat.card (H 0) < 32 ∨
      ∃ (m : ℕ) (g : G), g ∈ H 0 ∧ g ^ m.factorial ≠ 1 ∧
        Nat.card (H 0) < (m + 1) * 16) :
    ∃ x : Fin 5 → G, ∀ g : G, (∀ i, x i * g * (x i)⁻¹ ∈ H i) → g = 1 := by
  rcases bound with small | ⟨m, g, hg, power, bigger⟩
  · obtain ⟨rest, finish⟩ := choose_conjugates_of_small_initial_intersection 4 (H 0)
      (fun i => H i.succ)
      (fun i => solvable_normal_core_is_trivial _ radical (solvable i.succ)) small
    refine ⟨Fin.cons 1 rest, fun y all => finish y ?_ ?_⟩
    · simpa using all 0
    · intro i
      simpa using all i.succ
  · obtain ⟨first, drop⟩ := shrink_intersection_by_power (H 0) (H 1)
      (solvable_normal_core_is_trivial _ radical (solvable 1)) m hg power
    let K := conjugatedAt (H 1) first ⊓ H 0
    have small : Nat.card K < 2 ^ (3 + 1) := by
      change Nat.card K < 16
      by_contra! large
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left (m + 1) large).trans drop)) bigger
    obtain ⟨rest, finish⟩ := choose_conjugates_of_small_initial_intersection 3 K
      (fun i => H i.succ.succ)
      (fun i => solvable_normal_core_is_trivial _ radical (solvable i.succ.succ)) small
    refine ⟨Fin.cons 1 (Fin.cons first rest), fun y all => finish y ?_ ?_⟩
    · refine ⟨?_, ?_⟩
      · simpa [conjugatedAt, MulAut.conj_apply] using all 1
      · simpa using all 0
    · intro i
      simpa using all i.succ.succ

end SolvablePowerIntersection

#print axioms SolvablePowerIntersection.shrink_intersection_by_power
#print axioms SolvablePowerIntersection.five_conjugates_of_power_bound
