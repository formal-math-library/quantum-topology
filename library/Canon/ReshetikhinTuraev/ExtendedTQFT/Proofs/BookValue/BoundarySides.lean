/-
Functions on the bounding surface of a disjoint union of circles which tell the circles apart.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Page
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Signature.UnitObject
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Cells

/-!
# The sides of a disjoint union of circles

In a componentwise-signature bordism bicategory a power of the circle is bounded by one disc for
each circle.  So every function on the circles, with the values `0` and `1 / 2`, extends over the
bounding surface.  When the circles are the boundary of the page of an open book, there is one such
function for each slot.

## Main definitions

* `FurtherProofs.BookValue.HasSides A`: the functions on the manifold of `A` extend.

## Main results

* `FurtherProofs.BookValue.hasSides_power`: they do for the powers of the circle.
* `FurtherProofs.BookValue.HasSides.exists_labels`: the functions of the slots.
-/

open CategoryTheory Bicategory Set Function Bordism BordismB BordismB.CSig
open BordismPresentation.Model (circleObj)
open BordismPresentation.Signature (isEmpty_manifold_unit)
open DefectTQFT.SurgeryHQFT.OpenBook
open FurtherProofs.PlanarBook (power)

noncomputable section

namespace FurtherProofs.BookValue

/-- A function on the manifold of an object with the values `0` and `1 / 2` extends over the
bounding surface. -/
def HasSides (A : Obj) : Prop :=
  ∀ f : C(A.manifold.carrier, ℝ), (∀ y, f y = 0 ∨ f y = 1 / 2) →
    ∃ χ : C(A.bounding.carrier, ℝ), (∀ p, χ p = 0 ∨ χ p = 1 / 2) ∧
      ∀ y, χ (A.bounding.outEnd y) = f y

/-- A connected manifold has sides. -/
theorem HasSides.of_connected {A : Obj} [ConnectedSpace A.manifold.carrier] : HasSides A :=
  fun f hf => by
    obtain ⟨y⟩ : Nonempty A.manifold.carrier := inferInstance
    refine ⟨ContinuousMap.const _ (f y), fun _ => hf y, fun z => ?_⟩
    exact isPreconnected_univ.constant_of_mapsTo (T := {0, 1 / 2}) (toFinite _).isDiscrete
      f.continuous.continuousOn (fun y _ => hf y) (mem_univ y) (mem_univ z)

/-- Disjoint unions of objects with sides have sides. -/
theorem HasSides.of_isDisjointUnion {A B C : Obj} {s₁ : A.bounding.carrier → C.bounding.carrier}
    {s₂ : B.bounding.carrier → C.bounding.carrier} (h : A.IsDisjointUnion B C s₁ s₂)
    (hC : C.manifold = A.manifold.sum B.manifold) (hA : HasSides A) (hB : HasSides B) :
    HasSides C := fun f hf => by
  obtain ⟨⟨⟨i₁, i₂⟩, hc, ⟨l₁, -⟩, l₂, -⟩, ι₁, ι₂, e₁, e₂, o₁, o₂⟩ := h
  have key : ∀ {MA MB MC : ClosedOrientedManifold 1} (hC : MC = MA.sum MB)
      {i₁ : MA.carrier → MC.carrier} {i₂ : MB.carrier → MC.carrier},
      HEq i₁ (Sum.inl : MA.carrier → MA.carrier ⊕ MB.carrier) →
      HEq i₂ (Sum.inr : MB.carrier → MA.carrier ⊕ MB.carrier) →
      Continuous i₁ ∧ Continuous i₂ ∧ ∀ z : MC.carrier, (∃ v, z = i₁ v) ∨ ∃ v, z = i₂ v := by
    intro MA MB MC hC i₁ i₂ h₁ h₂
    subst hC
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    refine ⟨continuous_inl, continuous_inr, fun z => ?_⟩
    rcases z with v | v
    exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨v, rfl⟩]
  obtain ⟨c₁, c₂, hcov⟩ := key hC e₁ e₂
  obtain ⟨χ₁, h₁, h₁'⟩ := hA (f.comp ⟨ι₁, c₁⟩) fun y => hf _
  obtain ⟨χ₂, h₂, h₂'⟩ := hB (f.comp ⟨ι₂, c₂⟩) fun y => hf _
  have hbij : Bijective (Sum.elim s₁ s₂) := by
    refine ⟨i₁.sumElim i₂ fun a b hab => hc.disjoint.ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩ hab, fun z => ?_⟩
    rcases hc.codisjoint.top_le (mem_univ z) with ⟨a, ha⟩ | ⟨b, hb⟩
    exacts [⟨.inl a, ha⟩, ⟨.inr b, hb⟩]
  let e := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    (l₁.isLocalHomeomorph.continuous.sumElim l₂.isLocalHomeomorph.continuous)
    (l₁.isLocalHomeomorph.isOpenMap.sumElim l₂.isLocalHomeomorph.isOpenMap)
  have he₁ : ∀ a, e.symm (s₁ a) = .inl a := fun a => e.symm_apply_eq.2 rfl
  have he₂ : ∀ a, e.symm (s₂ a) = .inr a := fun a => e.symm_apply_eq.2 rfl
  refine ⟨⟨Sum.elim χ₁ χ₂ ∘ e.symm, (χ₁.continuous.sumElim χ₂.continuous).comp e.symm.continuous⟩,
    fun p => ?_, fun y => ?_⟩
  · rcases h : e.symm p with a | a
    · exact (h₁ a).imp (by simp [h]) (by simp [h])
    · exact (h₂ a).imp (by simp [h]) (by simp [h])
  · rcases hcov y with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact (congrArg (Sum.elim χ₁ χ₂) ((congrArg e.symm (o₁ _ v)).trans (he₁ _))).trans (h₁' v)
    · exact (congrArg (Sum.elim χ₁ χ₂) ((congrArg e.symm (o₂ _ v)).trans (he₂ _))).trans (h₂' v)

/-- **The powers of the circle have sides.** -/
theorem hasSides_power {B : ComponentwiseSignatureBordismBicategory}
    {D : ModularObjectData B.toSymMonBicat} (hx : (B.obj D.obj).manifold = circleObj) :
    ∀ n, HasSides (B.obj (power D n))
  | 0 => by
    have := isEmpty_manifold_unit B
    exact fun f hf => ⟨0, fun _ => Or.inl rfl, fun y => this.elim y⟩
  | n + 1 => by
    have : ConnectedSpace (B.obj D.obj).manifold.carrier := by
      rw [hx]
      exact inferInstanceAs (ConnectedSpace Circle)
    exact HasSides.of_isDisjointUnion (B.obj_tensor D.obj (power D n))
      (B.cells.obj_tensor _ _) .of_connected (hasSides_power hx n)

variable {n : ℕ}

/-- The points of the boundary of the page off the circle of a slot are far from the slot. -/
theorem half_le_of_boundary {p : ℂ} (h : p ∈ page n) (h' : p ∉ pageInterior n) (k : Fin n)
    (hk : ‖p - k.val‖ ≠ 1 / 20) : 1 / 2 ≤ ‖p - k.val‖ := by
  by_contra hlt
  refine h' ⟨norm_add_nine_lt_of_near (not_le.1 hlt).le, fun j => lt_of_le_of_ne (h.2 j) ?_⟩
  rintro hj
  have hjk : k ≠ j := fun e => hk (e ▸ hj.symm)
  have := norm_sub_slot_ge hj.ge (j := k.val) fun e => hjk (Fin.ext e)
  linarith

/-- **The labels of the boundary circles of the page** and their functions on the bounding
surface. -/
theorem HasSides.exists_labels {A : Obj} (hA : HasSides A) {c : A.manifold.carrier → ℂ}
    (hc : Continuous c) (h : ∀ y, c y ∈ page n) (h' : ∀ y, c y ∉ pageInterior n) :
    ∃ (slot : A.manifold.carrier → Option (Fin n)) (χ : Fin n → C(A.bounding.carrier, ℝ)),
      (∀ y, slot y = none → ‖c y + 9‖ = n + 9) ∧
      (∀ y k, slot y = some k → ‖c y - k.val‖ = 1 / 20) ∧
      (∀ k p, χ k p = 0 ∨ χ k p = 1 / 2) ∧
      ∀ k y, χ k (A.bounding.outEnd y) = if slot y = some k then 0 else 1 / 2 := by
  classical
  have hval : ∀ (k : Fin n) y, min (1 / 2) ((‖c y - k.val‖ - 1 / 20) * (10 / 9)) =
      if ‖c y - k.val‖ = 1 / 20 then 0 else 1 / 2 := fun k y => by
    split_ifs with hk
    · rw [hk]
      norm_num
    · have := half_le_of_boundary (h y) (h' y) k hk
      exact min_eq_left (by linarith)
  choose χ hχ hχ' using fun k : Fin n =>
    hA ⟨fun y => min (1 / 2) ((‖c y - k.val‖ - 1 / 20) * (10 / 9)), by fun_prop⟩ fun y => by
      rw [ContinuousMap.coe_mk, hval]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  have hslot : ∀ y, ∃ o : Option (Fin n), ∀ k, o = some k ↔ ‖c y - k.val‖ = 1 / 20 := fun y => by
    by_cases he : ∃ k : Fin n, ‖c y - k.val‖ = 1 / 20
    · obtain ⟨k, hk⟩ := he
      refine ⟨some k, fun j => ⟨fun e => Option.some_injective _ e ▸ hk, fun hj => ?_⟩⟩
      by_contra hne
      have := norm_sub_slot_ge hk.le (j := j.val) fun e => hne (congrArg some (Fin.ext e.symm))
      rw [hj] at this
      norm_num at this
    · exact ⟨none, fun k => iff_of_false (Option.some_ne_none k).symm fun hk => he ⟨k, hk⟩⟩
  choose slot hslot using hslot
  refine ⟨slot, χ, fun y hy => ?_, fun y k => (hslot y k).1, hχ, fun k y =>
    ((hχ' k y).trans (hval k y)).trans (if_congr (hslot y k).symm rfl rfl)⟩
  by_contra hne
  refine h' y ⟨lt_of_le_of_ne (h y).1 hne, fun k => lt_of_le_of_ne ((h y).2 k) fun e => ?_⟩
  exact Option.some_ne_none k (((hslot y k).2 e.symm).symm.trans hy)

end FurtherProofs.BookValue
