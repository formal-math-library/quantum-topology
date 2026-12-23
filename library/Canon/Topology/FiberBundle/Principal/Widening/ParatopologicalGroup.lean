import Canon.Topology.FiberBundle.Principal
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Homeomorph.Lemmas

open Bundle MulOpposite Set

example : ∃ t : TopologicalSpace (Multiplicative ℤ),
    ¬ @ContinuousInv (Multiplicative ℤ) t _ ∧
      ∃ P : @PrincipalBundle.{0} (Multiplicative ℤ) _ t PUnit.{1} _, Nonempty P.E := by
  letI t : TopologicalSpace (Multiplicative ℤ) :=
    { IsOpen := fun s => ∀ a ∈ s, ∀ b,
        Multiplicative.toAdd a ≤ Multiplicative.toAdd b → b ∈ s
      isOpen_univ := fun _ _ b _ => Set.mem_univ b
      isOpen_inter := fun s u hs hu a ha b hab => ⟨hs a ha.1 b hab, hu a ha.2 b hab⟩
      isOpen_sUnion := fun S hS a ha b hab => by
        obtain ⟨s, hsS, has⟩ := Set.mem_sUnion.1 ha
        exact Set.mem_sUnion.2 ⟨s, hsS, hS s hsS a has b hab⟩ }
  have hopen : ∀ s : Set (Multiplicative ℤ), IsOpen s ↔
      ∀ a ∈ s, ∀ b, Multiplicative.toAdd a ≤ Multiplicative.toAdd b → b ∈ s :=
    fun _ => Iff.rfl
  haveI hmul : ContinuousMul (Multiplicative ℤ) := by
    refine ⟨?_⟩
    rw [continuous_def]
    intro s hs
    rw [isOpen_prod_iff]
    intro a b hab
    refine ⟨{x | Multiplicative.toAdd a ≤ Multiplicative.toAdd x},
      {y | Multiplicative.toAdd b ≤ Multiplicative.toAdd y}, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hopen _).2 fun x (hx : Multiplicative.toAdd a ≤ Multiplicative.toAdd x)
        y hxy => le_trans hx hxy
    · exact (hopen _).2 fun x (hx : Multiplicative.toAdd b ≤ Multiplicative.toAdd x)
        y hxy => le_trans hx hxy
    · exact (le_refl (Multiplicative.toAdd a))
    · exact (le_refl (Multiplicative.toAdd b))
    · intro p hp
      have hx : Multiplicative.toAdd a ≤ Multiplicative.toAdd p.1 := (Set.mem_prod.1 hp).1
      have hy : Multiplicative.toAdd b ≤ Multiplicative.toAdd p.2 := (Set.mem_prod.1 hp).2
      have hab' : a * b ∈ s := hab
      have hle : Multiplicative.toAdd (a * b) ≤ Multiplicative.toAdd (p.1 * p.2) := by
        rw [toAdd_mul, toAdd_mul]
        exact add_le_add hx hy
      exact (hopen s).1 hs (a * b) hab' (p.1 * p.2) hle
  refine ⟨t, ?_, ?_⟩
  · intro h
    have hs : IsOpen {a : Multiplicative ℤ | 0 ≤ Multiplicative.toAdd a} :=
      (hopen _).2 fun a (ha : 0 ≤ Multiplicative.toAdd a) b hab => le_trans ha hab
    have h0 := (hopen _).1 (h.continuous_inv.isOpen_preimage _ hs) (Multiplicative.ofAdd 0)
      (by simp) (Multiplicative.ofAdd 1) (by simp)
    have h1 : (0 : ℤ) ≤ -1 := by simpa using h0
    omega
  · haveI : ContinuousSMul (Multiplicative ℤ)ᵐᵒᵖ (Multiplicative ℤ) := inferInstance
    refine ⟨{ E := Multiplicative ℤ
              proj := fun _ => PUnit.unit
              proj_smul := fun _ _ => rfl
              exists_trivialization := fun _ => ?_ }, ⟨(1 : Multiplicative ℤ)⟩⟩
    first
      | exact ⟨{ toOpenPartialHomeomorph :=
                  (Homeomorph.punitProd (Multiplicative ℤ)).symm.toOpenPartialHomeomorph
                 baseSet := univ
                 open_baseSet := isOpen_univ
                 source_eq := by first | rfl | simp
                 target_eq := by first | exact univ_prod_univ.symm | simp
                 proj_toFun := fun _ _ => rfl }, mem_univ _, fun _ _ _ => rfl⟩
      | exact ⟨{ toOpenPartialHomeomorph :=
                  (Homeomorph.punitProd).symm.toOpenPartialHomeomorph
                 baseSet := univ
                 open_baseSet := isOpen_univ
                 source_eq := by first | rfl | simp
                 target_eq := by first | exact univ_prod_univ.symm | simp
                 proj_toFun := fun _ _ => rfl }, mem_univ _, fun _ _ _ => rfl⟩
      | exact ⟨{ toPartialHomeomorph :=
                  (Homeomorph.punitProd (Multiplicative ℤ)).symm.toPartialHomeomorph
                 baseSet := univ
                 open_baseSet := isOpen_univ
                 source_eq := by first | rfl | simp
                 target_eq := by first | exact univ_prod_univ.symm | simp
                 proj_toFun := fun _ _ => rfl }, mem_univ _, fun _ _ _ => rfl⟩
