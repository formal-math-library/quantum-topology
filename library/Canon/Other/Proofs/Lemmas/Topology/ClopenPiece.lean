import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# A clopen piece carrying a homotopy equivalence has the fundamental group of the space

A path connected clopen piece of a set which is injective on fundamental groups into a space is
injective there too, being a retract of the set. It is surjective when a homotopy equivalence
into the space factors through it, as surjectivity does not depend on the base point.

## Main results

* `Canon.fundamentalGroup_map_surjective_of_joined`: the change of base point;
* `Canon.fundamentalGroup_map_bijective_of_isClopen`: the piece.
-/

noncomputable section

open Set Function
open Path.Homotopic.Quotient (mk mk_trans mk_symm mk_map trans_assoc trans_symm symm_trans
  refl_trans trans_refl)

namespace Canon

/-- A map surjective on fundamental groups at a point is so at every point joined to it. -/
theorem fundamentalGroup_map_surjective_of_joined {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x y : X} (h : Joined x y)
    (hf : Surjective (FundamentalGroup.map f x)) :
    Surjective (FundamentalGroup.map f y) := by
  obtain ⟨p⟩ := h
  intro q
  set P : Path.Homotopic.Quotient (f x) (f y) := (mk p).map f
  obtain ⟨r, hr⟩ := hf ((P.trans (FundamentalGroup.toPath q)).trans P.symm)
  induction r using Path.Homotopic.Quotient.ind with | mk γ =>
  refine ⟨mk ((p.symm.trans γ).trans p), ?_⟩
  have hγ : (mk γ).map f = (P.trans (FundamentalGroup.toPath q)).trans P.symm := hr
  show (mk ((p.symm.trans γ).trans p)).map f = FundamentalGroup.toPath q
  rw [← mk_map] at hγ ⊢
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, mk_trans, mk_symm, hγ]
  simp only [P, ← mk_map]
  rw [← trans_assoc, ← trans_assoc, symm_trans, refl_trans, trans_assoc, symm_trans, trans_refl]

/-- A path connected clopen piece of a set injective on fundamental groups, through which a
homotopy equivalence into the space factors, has the fundamental group of the space. -/
theorem fundamentalGroup_map_bijective_of_isClopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S Z W : Set X} (hSW : S ⊆ W) (hZW : Z ⊆ W) [PathConnectedSpace Z]
    (hinj : ∀ s, Injective (FundamentalGroup.map
      (⟨inclusion hSW, continuous_inclusion _⟩ : C(S, W)) s))
    {A : Set S} (hA : IsClopen A) (hZ : Z = Subtype.val '' A)
    (f : ContinuousMap.HomotopyEquiv Y W) (hf : ∀ y, (f.toFun y : X) ∈ Z) (y₀ : Y) (s : Z) :
    Bijective (FundamentalGroup.map
      (⟨inclusion hZW, continuous_inclusion _⟩ : C(Z, W)) s) := by
  classical
  set i : C(Z, W) := ⟨inclusion hZW, continuous_inclusion _⟩
  set j : C(S, W) := ⟨inclusion hSW, continuous_inclusion _⟩
  have hZS : Z ⊆ S := hZ ▸ Subtype.coe_image_subset S A
  refine ⟨?_, ?_⟩
  · let k : C(Z, S) := ⟨inclusion hZS, continuous_inclusion _⟩
    have hkA : ∀ x, k x ∈ A := fun x => by
      obtain ⟨a, ha, hax⟩ := hZ.subset x.2
      rwa [show k x = a from Subtype.ext hax.symm]
    let r : S → Z := fun x => if hx : x ∈ A then ⟨x, hZ.symm.subset ⟨x, hx, rfl⟩⟩ else s
    have hr : Continuous r := by
      refine continuous_def.2 fun V hV => ?_
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      have : r ⁻¹' (Subtype.val ⁻¹' V') =
          A ∩ Subtype.val ⁻¹' V' ∪ Aᶜ ∩ {_x | (s : X) ∈ V'} := by
        ext x
        by_cases hx : x ∈ A <;> simp [r, hx]
      rw [this]
      exact (hA.2.inter (hV'.preimage continuous_subtype_val)).union
        (hA.compl.2.inter isOpen_const)
    have hrk : (⟨r, hr⟩ : C(S, Z)).comp k = ContinuousMap.id Z := ContinuousMap.ext fun x =>
      (dif_pos (hkA x)).trans (Subtype.ext rfl)
    have hk : Injective (FundamentalGroup.map k s) := fundamentalGroup_map_injective_of_comp
      (g := ⟨r, hr⟩) (by rw [hrk]; exact fundamentalGroup_map_id_injective s)
    intro p q hpq
    refine hk (hinj (k s) ?_)
    rw [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]
    exact hpq
  · let m : C(Y, Z) :=
      ⟨fun y => ⟨f.toFun y, hf y⟩,
        (continuous_subtype_val.comp f.toFun.continuous).subtype_mk _⟩
    have hfs : Surjective (FundamentalGroup.map (i.comp m) y₀) := by
      rw [show i.comp m = f.toFun from rfl]
      exact ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv f).fullyFaithfulFunctor.map_bijective
        _ _).2
    refine fundamentalGroup_map_surjective_of_joined i (PathConnectedSpace.joined (m y₀) s)
      fun q => ?_
    obtain ⟨p, hp⟩ := hfs q
    exact ⟨FundamentalGroup.map m y₀ p,
      (fundamentalGroup_map_comp_apply i m y₀ p).symm.trans hp⟩

end Canon
