import Canon.CobordismProgram.InvertibleTheories.Proofs.PicardPart
import Canon.Lemmas.SSet.KanHomotopy
import Canon.Lemmas.StandardForms.AnySize.Proofs.InvertiblePieces
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Pieces

/-!
# The maximal Picard subgroupoid of a piece of a target

An object of a retracting subdiagram of a target is invertible there as soon as it is invertible in
the whole target: its inverse, and the paths that show it to be one, retract into the subdiagram.
With the same fact for morphisms, the maximal Picard subgroupoid of a piece consists of the
simplices of the piece that lie in the maximal Picard subgroupoid of the target.

## Main results

* `StandardForms.AnySize.isInvertibleObj_of_curriedIncl`
* `StandardForms.AnySize.mem_picardLevel_of_curriedIncl`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram CobordismLurie.AnyUniverse
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace StandardForms.AnySize

section Diagram

variable {D : Type} [SmallCategory D] [CountableCategory D] {X : D ⥤ SSet.{w}}

/-- Countably many simplices lie in a subdiagram with a retraction to a given retracting one. -/
theorem exists_retraction_of_countable {Y : SubDiagram X} (hY : RetractsCountable Y)
    {E : Set (Σ d, (total X).obj d)} (hE : E.Countable) :
    ∃ (S : SubDiagram X) (r : S.toFunctor ⟶ Y.toFunctor), (∀ a ∈ E, a.2 ∈ S.obj a.1) ∧
      ∀ d (z : S.toFunctor.obj d), z.1 ∈ Y.obj d → (r.app d z).1 = z.1 := by
  let S : SubDiagram X :=
    { obj := fun d ↦ Set.range fun p : Σ a : E, (a.1.1 ⟶ d) ↦ (total X).map p.2 p.1.1.2
      map := by
        rintro d e g _ ⟨⟨a, f⟩, rfl⟩
        exact ⟨⟨a, f ≫ g⟩, Functor.map_comp_apply (total X) f g a.1.2⟩ }
  have := hE.to_subtype
  obtain ⟨r, hr⟩ := hY S fun d => Set.countable_range _
  exact ⟨S, r, fun a ha => ⟨⟨⟨a, ha⟩, 𝟙 _⟩, Functor.map_id_apply (total X) a.1 a.2⟩, hr⟩

end Diagram

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The face and degeneracy maps of the total diagram of a `Γ`-object. -/
theorem total_map_level (a : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    {k l : SimplexCategoryᵒᵖ} (g : k ⟶ l) (z : ((C.obj a).obj K).obj k) :
    (total (Functor.uncurry.obj C)).map ((𝟙 (a, K), g) : ((a, K), k) ⟶ ((a, K), l)) z =
      ((C.obj a).obj K).map g z := by
  simp [total]

/-- The maps of `Γ` on the total diagram of a `Γ`-object. -/
theorem total_map_gamma {a b : SegalGamma} (φ : a ⟶ b) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (k : SimplexCategoryᵒᵖ) (z : ((C.obj a).obj K).obj k) :
    (total (Functor.uncurry.obj C)).map
        (((φ, 𝟙 K), 𝟙 k) : ((a, K), k) ⟶ ((b, K), k)) z = ((C.map φ).app K).app k z := by
  simp [total]

/-- **Invertibility of objects descends to retracting subdiagrams**: an object of such a subdiagram
is invertible when it is invertible in the whole target. -/
theorem isInvertibleObj_of_curriedIncl (hC : IsSymmetricMonoidalComplete C)
    {Y : SubDiagram (Functor.uncurry.obj C)} (hY : RetractsCountable Y)
    {x : ((Y.curried.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌}
    (h : IsInvertibleObj C (objMap (Y.curriedIncl.app (1 : ℕ)) x)) :
    IsInvertibleObj Y.curried x := by
  obtain ⟨y, p, e, h₀, -, h₂⟩ := h
  have hYc := hY.isSymmetricMonoidalComplete_curried hC
  have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (zeroIndex n))) := (hC.2 (1 : ℕ)).2.1 _
  have edge : ∀ {a b : (C.obj (1 : ℕ)).Obj}, IsEquivalentObj (C.obj (1 : ℕ)) a b →
      Nonempty (SSet.Edge a b) := fun {a b} h =>
    (Equivalence.eqvGen_iff
      ⟨fun x => ⟨SSet.Edge.id x⟩, fun ⟨e⟩ => SSet.KanHomotopy.exists_edge_symm e,
        fun ⟨e⟩ ⟨e'⟩ => SSet.KanHomotopy.exists_edge_trans e e'⟩).1
      ((SSet.π₀.mk_eq_mk_iff a b).1
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) a b).1 h))
  obtain ⟨s₀⟩ := edge h₀
  obtain ⟨s₂⟩ := edge h₂
  obtain ⟨S, r, hS, hr⟩ := exists_retraction_of_countable hY
    (E := {⟨(((2 : ℕ), op (zeroIndex n)), op ⦋0⦌), p⟩, ⟨(((0 : ℕ), op (zeroIndex n)), op ⦋0⦌), e⟩,
      ⟨(((1 : ℕ), op (zeroIndex n)), op ⦋1⦌), s₀.edge⟩,
      ⟨(((1 : ℕ), op (zeroIndex n)), op ⦋1⦌), s₂.edge⟩}) (Set.toFinite _).countable
  have hp := hS ⟨(((2 : ℕ), op (zeroIndex n)), op ⦋0⦌), p⟩ (by simp)
  have he := hS ⟨(((0 : ℕ), op (zeroIndex n)), op ⦋0⦌), e⟩ (by simp)
  have hs₀ := hS ⟨(((1 : ℕ), op (zeroIndex n)), op ⦋1⦌), s₀.edge⟩ (by simp)
  have hs₂ := hS ⟨(((1 : ℕ), op (zeroIndex n)), op ⦋1⦌), s₂.edge⟩ (by simp)
  -- the retracted product and unit
  let p' : ((Y.curried.obj (2 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ := r.app _ ⟨p, hp⟩
  let e' : ((Y.curried.obj (0 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ := r.app _ ⟨e, he⟩
  -- a face of the retracted path is the retraction of the image of a point
  have face : ∀ {a : SegalGamma} (i : Fin 2) (φ : @Quiver.Hom SegalGamma _ a (1 : ℕ))
      {s : ((C.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋1⦌} (hs : s ∈ S.obj (((1 : ℕ), _), op ⦋1⦌))
      {q : (C.obj a).Obj} (hq : q ∈ S.obj ((a, _), op ⦋0⦌)),
      ((C.obj (1 : ℕ)).obj (op (zeroIndex n))).δ i s = objMap (C.map φ) q →
        ((Y.curried.obj (1 : ℕ)).obj (op (zeroIndex n))).δ i (r.app (_, _) ⟨s, hs⟩) =
          objMap (Y.curried.map φ) (r.app (_, _) ⟨q, hq⟩) := fun {a} i φ {s} hs {q} hq h =>
    (NatTrans.naturality_apply r ((𝟙 _, (SimplexCategory.δ i).op) :
        ((((1 : ℕ), op (zeroIndex n)), op ⦋1⦌) : (SegalGamma × _) × SimplexCategoryᵒᵖ) ⟶
          (((1 : ℕ), op (zeroIndex n)), op ⦋0⦌)) ⟨s, hs⟩).symm.trans
      ((congrArg (r.app _) (Subtype.ext ((total_map_level _ _ _ _).trans
        (h.trans (total_map_gamma φ _ _ _).symm)))).trans
          (NatTrans.naturality_apply r (((φ, 𝟙 _), 𝟙 _) :
            (((a, op (zeroIndex n)), op ⦋0⦌) : (SegalGamma × _) × SimplexCategoryᵒᵖ) ⟶
              (((1 : ℕ), op (zeroIndex n)), op ⦋0⦌)) ⟨q, hq⟩))
  refine ⟨objMap (Y.curried.map (SegalGamma.segalMorphism 2 1)) p', p', e', ?_,
    IsEquivalentObj.refl _ _, ?_⟩
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hYc.2 (1 : ℕ)) _ _).2
      (SSet.π₀.sound ⟨r.app _ ⟨s₀.edge, hs₀⟩, face 1 _ hs₀ hp s₀.src_eq, ?_⟩)
    refine (NatTrans.naturality_apply r ((𝟙 _, (SimplexCategory.δ 0).op) :
        ((((1 : ℕ), op (zeroIndex n)), op ⦋1⦌) : (SegalGamma × _) × SimplexCategoryᵒᵖ) ⟶
          (((1 : ℕ), op (zeroIndex n)), op ⦋0⦌)) ⟨s₀.edge, hs₀⟩).symm.trans (Subtype.ext ?_)
    have h := (total_map_level _ _ (SimplexCategory.δ 0).op s₀.edge).trans s₀.tgt_eq
    exact (hr _ _ ((congrArg (· ∈ Y.obj _) h).mpr x.2)).trans h
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (hYc.2 (1 : ℕ)) _ _).2
      (SSet.π₀.sound ⟨r.app _ ⟨s₂.edge, hs₂⟩, face 1 _ hs₂ hp s₂.src_eq,
        face 0 _ hs₂ he s₂.tgt_eq⟩)

/-- **The maximal Picard subgroupoid of a piece** consists of the simplices of the piece which the
subgroupoid of the whole target keeps. -/
theorem mem_picardLevel_of_curriedIncl (hC : IsSymmetricMonoidalComplete C)
    {Y : SubDiagram (Functor.uncurry.obj C)} (hY : RetractsCountable Y) {k : SegalGamma}
    {m : (Fin n → SimplexCategory)ᵒᵖ} {q : SimplexCategoryᵒᵖ} {s : ((Y.curried.obj k).obj m).obj q}
    (hs : ((Y.curriedIncl.app k).app m).app q s ∈ (picardSubgroupoid.level C k m).obj q) :
    s ∈ (picardSubgroupoid.level Y.curried k m).obj q := fun φ v => by
  refine ⟨fun g => isInvertibleObj_of_curriedIncl hC hY ?_,
    fun j hj hjn g => isInvertible_of_curriedIncl hY _ ?_⟩
  · exact (congrArg (IsInvertibleObj C) (picardPart_app _ φ g v s)).mp ((hs φ v).1 g)
  · exact (congrArg (IsInvertible _) (picardPart_app _ φ g v s)).mp ((hs φ v).2 j hj hjn g)

end StandardForms.AnySize
