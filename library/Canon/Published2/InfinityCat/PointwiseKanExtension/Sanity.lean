import Canon.InfinityFoundations.KanExtension.Sanity
import Canon.Published2.InfinityCat.PointwiseKanExtension

/-!
# Tests for left Kan extensions at one object

* The objects of a full subcategory over `x` form a full subcategory of the slice.
* A functor is a left Kan extension of its restriction to a full subcategory at every object exactly
  when it is a pointwise left Kan extension along the inclusion.
* A left Kan extension of the empty functor has initial objects as values.
* In preorders the value is a least upper bound; there are an example and a counterexample.
-/

namespace Published2.PointwiseKanExtension.Sanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

variable {C D E : SSet.{u}}

/-- A vertex `c` of `C` underlies an object over `d` exactly when there is an edge `f c ⟶ d`. -/
theorem exists_fst_eq_iff (f : C ⟶ D) (d : D _⦋0⦌) (c : C _⦋0⦌) :
    (∃ v : (pullback f (Export.sliceOverVertexForget d)) _⦋0⦌, (pullback.fst f _).app _ v = c) ↔
      ∃ e : D _⦋1⦌, D.δ 1 e = f.app _ c ∧ D.δ 0 e = d := by
  rw [← Export.SliceForgetSanity.exists_forget_eq_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := f) (g := Export.sliceOverVertexForget d)) (op ⦋0⦌)) v).symm⟩
  · rintro ⟨v, hv⟩
    let l : (Δ[0] : SSet.{u}) ⟶ pullback f (Export.sliceOverVertexForget d) :=
      pullback.lift (SSet.yonedaEquiv.symm c) (SSet.yonedaEquiv.symm v) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact hv.symm)
    have hl : (pullback.fst f (Export.sliceOverVertexForget d)).app _ (SSet.yonedaEquiv l) = c := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    exact ⟨SSet.yonedaEquiv l, hl⟩

/-- For the inclusion of a full subcategory the objects over `x` form the full subcategory of the
slice on the arrows with source in the subcategory. -/
theorem range_snd_fullSubcomplex (P : Set (C _⦋0⦌)) (x : C _⦋0⦌) :
    SSet.Subcomplex.range (pullback.snd (InfinityCat.fullSubcomplex C P).ι
        (Export.sliceOverVertexForget x)) =
      InfinityCat.fullSubcomplex (SSet.sliceOverVertex x)
        {v | (Export.sliceOverVertexForget x).app _ v ∈ P} := by
  have hmap {n : SimplexCategory} (s : (SSet.sliceOverVertex x).obj (op n)) (v : ⦋0⦌ ⟶ n) :
      (Export.sliceOverVertexForget x).app _ ((SSet.sliceOverVertex x).map v.op s) =
        C.map v.op ((Export.sliceOverVertexForget x).app _ s) :=
    NatTrans.naturality_apply (Export.sliceOverVertexForget x) v.op s
  ext ⟨n⟩ s
  constructor
  · rintro ⟨t, rfl⟩ v
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := (InfinityCat.fullSubcomplex C P).ι) (g := Export.sliceOverVertexForget x)) (op n)) t
    change (Export.sliceOverVertexForget x).app _ _ ∈ P
    exact Set.mem_of_eq_of_mem ((hmap _ v).trans (congrArg (C.map v.op) h.symm))
      (((pullback.fst (InfinityCat.fullSubcomplex C P).ι _).app (op n) t).2 v)
  · intro hs
    let l : SSet.stdSimplex.obj n ⟶ pullback (InfinityCat.fullSubcomplex C P).ι
        (Export.sliceOverVertexForget x) :=
      pullback.lift (SSet.yonedaEquiv.symm ⟨(Export.sliceOverVertexForget x).app _ s,
        fun v => hmap s v ▸ hs v⟩) (SSet.yonedaEquiv.symm s) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
          exact (congrArg ((InfinityCat.fullSubcomplex C P).ι.app (op n))
            (Equiv.apply_symm_apply _ _)).trans
              (congrArg ((Export.sliceOverVertexForget x).app (op n))
                (Equiv.apply_symm_apply _ _)).symm)
    refine ⟨SSet.yonedaEquiv l, ?_⟩
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A left Kan extension of the empty functor has initial objects as values. -/
theorem isLeftKanExtendedAt_empty_iff (G : C ⟶ E) (x : C _⦋0⦌) :
    IsLeftKanExtendedAt ∅ G x ↔ InfinityCat.IsStronglyInitial (G.app _ x) := by
  have : IsEmpty ((pullback (InfinityCat.fullSubcomplex C ∅).ι
      (Export.sliceOverVertexForget x)) _⦋0⦌) :=
    ⟨fun v => ((pullback.fst (InfinityCat.fullSubcomplex C ∅).ι _).app _ v).2 (𝟙 _)⟩
  exact InfinityCat.isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _

section Preorder

variable {Q R : Type u} [Preorder Q] [Preorder R]

/-- For functors to nerves of preorders, the values of `F` at the objects over `q` are its values at
the `c` with `f c ≤ q`. -/
theorem range_fst_comp (f : C ⟶ nerve Q) (F : C ⟶ nerve R) (q : (nerve Q) _⦋0⦌) :
    Set.range (fun k => nerveEquiv
        ((pullback.fst f (Export.sliceOverVertexForget q) ≫ F).app (op ⦋0⦌) k)) =
      {r | ∃ c : C _⦋0⦌,
        nerveEquiv (f.app _ c) ≤ nerveEquiv q ∧ nerveEquiv (F.app _ c) = r} := by
  have key (c : C _⦋0⦌) : nerveEquiv (f.app _ c) ≤ nerveEquiv q ↔
      ∃ v, (pullback.fst f (Export.sliceOverVertexForget q)).app (op ⦋0⦌) v = c :=
    (InfinityFoundations.KanExtensionSanity.exists_edge_nerve_iff _ _).symm.trans <|
      (exists_congr fun e => and_congr (Eq.congr_right (nerveEquiv.symm_apply_apply _))
        (Eq.congr_right (nerveEquiv.symm_apply_apply _))).trans (exists_fst_eq_iff f q c).symm
  ext r
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (key _).2 ⟨v, rfl⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨v, rfl⟩ := (key c).1 hc
    exact ⟨v, rfl⟩

/-- A functor of preorders is a left Kan extension at `x` when its value at `x` is the least upper
bound of its values at the elements of `P` below `x`. -/
theorem isLeftKanExtendedAt_nerve_iff (P : Set ((nerve Q) _⦋0⦌)) (G : nerve Q ⟶ nerve R)
    (x : (nerve Q) _⦋0⦌) : IsLeftKanExtendedAt P G x ↔
      IsLUB {r | ∃ p ∈ P, nerveEquiv p ≤ nerveEquiv x ∧ nerveEquiv (G.app _ p) = r}
        (nerveEquiv (G.app _ x)) := by
  have h0 : SSet.ι₀ ≫ (pullback.snd (InfinityCat.fullSubcomplex (nerve Q) P).ι
      (Export.sliceOverVertexForget x) ▷ Δ[1]) ≫ InfinityFoundations.sliceOverCone x ≫ G =
        pullback.fst _ _ ≫ (InfinityCat.fullSubcomplex (nerve Q) P).ι ≫ G := by
    rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀,
      InfinityFoundations.KanExtensionSanity.ι₀_sliceOverCone, pullback.condition_assoc]
  have h1 : SSet.ι₁ ≫ (pullback.snd (InfinityCat.fullSubcomplex (nerve Q) P).ι
      (Export.sliceOverVertexForget x) ▷ Δ[1]) ≫ InfinityFoundations.sliceOverCone x ≫ G =
        SSet.const (G.app _ x) := by
    rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁,
      InfinityFoundations.KanExtensionSanity.ι₁_sliceOverCone, SSet.const_comp, SSet.comp_const]
  obtain ⟨r, hr⟩ := nerveEquiv.symm.surjective (G.app _ x)
  rw [IsLeftKanExtendedAt, ← hr, InfinityCat.isColimitCocone_nerve_iff, h0, h1, range_fst_comp,
    Equiv.apply_symm_apply, and_iff_right (congrArg SSet.const hr.symm)]
  refine iff_of_eq (congrArg (IsLUB · r) (Set.ext fun s => ⟨?_, ?_⟩))
  · rintro ⟨c, hc, hs⟩
    exact ⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff c.1).1 c.2, hc, hs⟩
  · rintro ⟨p, hp, hc, hs⟩
    exact ⟨⟨p, (InfinityCat.vertex_mem_fullSubcomplex_iff p).2 hp⟩, hc, hs⟩

/-- In preorders every functor is a left Kan extension at the objects of the subcategory. -/
theorem isLeftKanExtendedAt_of_mem {P : Set ((nerve Q) _⦋0⦌)} (G : nerve Q ⟶ nerve R)
    {x : (nerve Q) _⦋0⦌} (hx : x ∈ P) : IsLeftKanExtendedAt P G x := by
  refine (isLeftKanExtendedAt_nerve_iff P G x).2 ⟨?_, fun r hr => hr ⟨x, hx, le_rfl, rfl⟩⟩
  rintro _ ⟨p, -, hp, rfl⟩
  obtain ⟨e, h1, h0⟩ := (InfinityFoundations.KanExtensionSanity.exists_edge_nerve_iff _ _).2 hp
  have h := InfinityCat.nerve_le_of_edge G e
  rw [h1, h0] at h
  have hv (y : (nerve Q) _⦋0⦌) : nerveEquiv.symm (nerveEquiv y) = y := nerveEquiv.symm_apply_apply y
  exact hv p ▸ hv x ▸ h

/-- The identity of `0 < 1` is not a left Kan extension at `1` of its restriction to `0`. -/
theorem not_isLeftKanExtendedAt_bool :
    ¬ IsLeftKanExtendedAt {x : (nerve Bool) _⦋0⦌ | nerveEquiv x = false} (𝟙 (nerve Bool))
      (nerveEquiv.symm true) := by
  intro h
  have h1 : true ≤ false := ((isLeftKanExtendedAt_nerve_iff _ _ _).1 h).2 (by
    rintro _ ⟨p, hp, -, rfl⟩
    exact le_of_eq hp)
  exact absurd h1 (by decide)

end Preorder

/-- **The source's notion.** A functor is a left Kan extension of its restriction to a full
subcategory at every object exactly when it is a pointwise left Kan extension of this restriction
along the inclusion, with the identity as transformation. -/
theorem forall_isLeftKanExtendedAt_iff [C.Quasicategory] [E.Quasicategory] (P : Set (C _⦋0⦌))
    (G : C ⟶ E) : (∀ x, IsLeftKanExtendedAt P G x) ↔
      InfinityFoundations.IsPointwiseLeftKanExtension (InfinityCat.fullSubcomplex C P).ι
        ((InfinityCat.fullSubcomplex C P).ι ≫ G) G
        (fst _ Δ[1] ≫ (InfinityCat.fullSubcomplex C P).ι ≫ G) := by
  -- a composite with a constant transformation
  have key {K : SSet.{u}} (c : K ⊗ Δ[1] ⟶ E) :
      (K ◁ SSet.stdSimplex.δ 2) ≫ (K ◁ SSet.stdSimplex.σ 0) ≫ c = fst _ _ ≫ SSet.ι₀ ≫ c ∧
      (K ◁ SSet.stdSimplex.δ 0) ≫ (K ◁ SSet.stdSimplex.σ 0) ≫ c = c ∧
      (K ◁ SSet.stdSimplex.δ 1) ≫ (K ◁ SSet.stdSimplex.σ 0) ≫ c = c := by
    simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    refine ⟨?_, ?_, ?_⟩
    · congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (InfinityCat.stdSimplex_hom_ext fun x => SSet.stdSimplex.obj₀Equiv.injective ?_)
      have h : ∀ i : Fin 2, (Fin.predAbove 0 (Fin.succAbove (2 : Fin 3) i) : Fin 2) = 0 := by decide
      exact h (SSet.stdSimplex.obj₀Equiv x.2)
    · refine (congrArg (fun φ => (K ◁ φ) ≫ c) (CosimplicialObject.δ_comp_σ_self
        (X := SSet.stdSimplex.{u}) (i := (0 : Fin 2)))).trans ?_
      simp
    · refine (congrArg (fun φ => (K ◁ φ) ≫ c) (CosimplicialObject.δ_comp_σ_succ
        (X := SSet.stdSimplex.{u}) (i := (0 : Fin 2)))).trans ?_
      simp
  have hcone (x : C _⦋0⦌) : SSet.ι₀ ≫ (pullback.snd (InfinityCat.fullSubcomplex C P).ι
      (Export.sliceOverVertexForget x) ▷ Δ[1]) ≫ InfinityFoundations.sliceOverCone x ≫ G =
        pullback.fst _ _ ≫ (InfinityCat.fullSubcomplex C P).ι ≫ G := by
    rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀,
      InfinityFoundations.KanExtensionSanity.ι₀_sliceOverCone, pullback.condition_assoc]
  constructor
  · intro h
    refine ⟨by simp, by simp, fun x => ?_⟩
    obtain ⟨h2, h0, h1⟩ := key ((pullback.snd (InfinityCat.fullSubcomplex C P).ι
      (Export.sliceOverVertexForget x) ▷ Δ[1]) ≫ InfinityFoundations.sliceOverCone x ≫ G)
    refine ⟨_, h2.trans ?_, h0, h1.symm ▸ h x⟩
    rw [hcone, whiskerRight_fst_assoc]
  · rintro ⟨-, -, h⟩ x
    obtain ⟨h2, h0, h1⟩ := key ((pullback.snd (InfinityCat.fullSubcomplex C P).ι
      (Export.sliceOverVertexForget x) ▷ Δ[1]) ≫ InfinityFoundations.sliceOverCone x ≫ G)
    obtain ⟨σ, hσ2, hσ0, hσ⟩ := h x
    have h3 := InfinityFoundations.KanExtensionSanity.isColimitCocone_composite_congr σ _
      (hσ2.trans (h2.trans (by rw [hcone, whiskerRight_fst_assoc])).symm) (hσ0.trans h0.symm) hσ
    rwa [h1] at h3

end Published2.PointwiseKanExtension.Sanity
