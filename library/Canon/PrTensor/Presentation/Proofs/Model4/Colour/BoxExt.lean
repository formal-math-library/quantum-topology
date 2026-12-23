import Canon.PrTensor.Presentation.Proofs.Model.LevelIconExtension

/-!
# Comparisons at one box

Natural families at one pair of points, one for each subset of colours, which commute with the
comparisons of products and of units of two morphisms of level diagrams are known at the single
colours. A row and a column of a grid share their boxes, so this identifies the components there
of icons built along the rows with those of icons built along the columns.

## Main results

* `BraidedDualizability.BrTensModel.boxApp_ext_single`: the uniqueness statement.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel

open Canon TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {L L' : LevelData k m P}
  {F G : LevelHom L L'} {i j : P} {h : i ≤ j}

/-- A family at one pair of points commutes with the comparisons of products and units. -/
structure IsBoxFamily (η : ∀ S, (F.hom S).app i j h ⟶ (G.hom S).app i j h) : Prop where
  /-- Compatibility with products. -/
  ν_comm : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) (X : (L.collage T).Cell i j h)
    (Y : (L.collage U).Cell i j h),
    (F.ν s h X Y).hom ≫ (η W).app (L.times s h X Y) =
      (L'.prod s).map h ((η T).app X) ((η U).app Y) ≫ (G.ν s h X Y).hom
  /-- Compatibility with units. -/
  oneIso_comm : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S),
    (F.oneIso hS h).hom ≫ (η S).app ((L.one hS).cell i j h) = (G.oneIso hS h).hom

/-- The components of an icon at one pair of points form such a family. -/
theorem isBoxFamily_app (θ : F ⟶ G) : IsBoxFamily fun S ↦ (θ.app S).app i j h where
  ν_comm s X Y := θ.ν_comm s h X Y
  oneIso_comm hS := θ.oneIso_comm hS h

/-- Families at one pair of points are known at the single colours. -/
theorem boxApp_ext_single {single : Fin m → Fin m → Bool} (hs : IsSingleColour single)
    (hL : L.IsMoritaLevel) {η η' : ∀ S, (F.hom S).app i j h ⟶ (G.hom S).app i j h}
    (hη : IsBoxFamily η) (hη' : IsBoxFamily η') (w : ∀ a, η (single a) = η' (single a))
    (S : Fin m → Bool) : η S = η' S := by
  classical
  suffices key : ∀ (n : ℕ) (S : Fin m → Bool), (∀ x : Fin m, S x = true → x.1 < n) →
      η S = η' S from key m S fun x _ ↦ x.2
  intro n
  induction n with
  | zero =>
    intro S hS
    have hE : IsColourEmpty S := fun x ↦ by
      cases e : S x
      · rfl
      · exact absurd (hS x e) (Nat.not_lt_zero _)
    refine NatTrans.ext (funext fun X ↦ LevelData.IsUnitCollage.app_eq hL.isUnitCollage hE h
      ((F.hom S).cocontinuous i j h) ((G.hom S).cocontinuous i j h) (η S).app (η' S).app
      (fun v ↦ (η S).naturality v) (fun v ↦ (η' S).naturality v) ?_ X)
    rw [← cancel_epi (F.oneIso hE h).hom, hη.oneIso_comm, hη'.oneIso_comm]
  | succ n ih =>
    intro S hS
    by_cases hn : ∃ x : Fin m, S x = true ∧ x.1 = n
    · obtain ⟨x, hx, rfl⟩ := hn
      obtain ⟨S', s, hS'⟩ := hs.exists_rest hx
      have h' := ih S' fun y hy ↦ by
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y (s.apply_right hy))) fun e ↦ ?_
        rw [Fin.ext e, hS'] at hy
        exact Bool.noConfusion hy
      refine (hL.isBase_pairs s i j h).natTrans_ext ((F.hom S).cocontinuous i j h)
        ((G.hom S).cocontinuous i j h) fun p ↦ ?_
      change (η S).app (L.times s h p.1 p.2) = (η' S).app (L.times s h p.1 p.2)
      rw [← cancel_epi (F.ν s h p.1 p.2).hom, hη.ν_comm, hη'.ν_comm, w x, h']
    · exact ih S fun y hy ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y hy))
        fun e ↦ hn ⟨y, hy, e⟩

end BraidedDualizability.BrTensModel

end
