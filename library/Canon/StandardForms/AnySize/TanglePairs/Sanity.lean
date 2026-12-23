import Canon.HigherCat.Pointed.Sanity
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.PairsOverObjects
import Canon.FurtherTheorems.TangleHypothesis.Pairs.Sanity
import Canon.StandardForms.AnySize.TangleOrigin.Sanity
import Canon.StandardForms.AnySize.TanglePairs

/-!
# Tests for the values of functors out of the lifted tangles

* For every target the pairs with a given object `x` are the `m`-fold endomorphisms of `x`, and for
  `m = 0` the pairs are the pairs of objects.
* For an `(∞, m + k)`-category the object of a pair may be taken to be an object of it.
* In an ordinary higher category the pairs are the objects with an `m`-fold endomorphism: the loops
  at an object for `m = 1`, and in a set, for `0 < m`, the elements alone.
* The pair of a functor consists of its values at the lifted empty tangle and at the lifted point.
  Counting points with a weight `c` has the pair of the object and the endomorphism `c`.
* For functors that are constant on the empty tangles this is evaluation at the origin.
* In the lowest universe the pairs and the pair of a functor are those for small targets.  So the
  ordered set `{0 < 1}` has two pairs for `m = 1`.
-/

namespace StandardForms.AnySize

namespace TanglePairsSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherTangle InfinityCat FurtherTheorems.TangleHypothesis SSet.modelCategoryQuillen

universe w

/-- The families of intervals, in the universe `w`. -/
noncomputable abbrev intervals (n : ℕ) : NUpleSimplicialSpace.{w} n :=
  IntN n ⋙ SSet.uliftFunctor.{w, 0}

/-- The families of unit intervals, in the universe `w`. -/
noncomputable def unit (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) : ((intervals.{w} n).obj K) _⦋0⦌ :=
  ULift.up (IntN.unit n K)

section Cylinder

variable {X Y : SSet.{0}}

/-- A simplex of the cylinder over a lifted simplicial set, in the lowest universe. -/
def lower {L : SimplexCategoryᵒᵖ}
    (p : (SSet.uliftFunctor.{w, 0}.obj X ⊗ (Δ[1] : SSet.{w})).obj L) :
    (X ⊗ (Δ[1] : SSet.{0})).obj L :=
  (ULift.down p.1, SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2))

/-- A map out of a cylinder, in the universe `w`. -/
def liftCylinder (c : X ⊗ (Δ[1] : SSet.{0}) ⟶ Y) :
    SSet.uliftFunctor.{w, 0}.obj X ⊗ (Δ[1] : SSet.{w}) ⟶ SSet.uliftFunctor.{w, 0}.obj Y where
  app L := TypeCat.ofHom fun p => ULift.up (c.app L (lower p))
  naturality L L' f := by
    ext p
    exact congrArg ULift.up (NatTrans.naturality_apply c f (lower p))

/-- An end of the homotopy that a natural cylinder on the source gives on coherent maps. -/
theorem comp_pair {n : ℕ} {A : NUpleSimplicialSpace.{w} n}
    {c : ∀ K, A.obj K ⊗ (Δ[1] : SSet.{w}) ⟶ A.obj K}
    (hc : ∀ K K' (g : K ⟶ K'), A.map g ▷ Δ[1] ≫ c K' = c K ≫ A.map g)
    (C : NUpleSimplicialSpace.{w} n) {α : A ⟶ A} (j : Fin 2) (e : ∀ X : SSet.{w}, X ⟶ X ⊗ Δ[1])
    (he : ∀ X L x, (e X).app L x =
      (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ j)))
    (h : ∀ K, e _ ≫ c K = α.app K) :
    e _ ≫ coherentNat.pair c hc C = coherentNat.precomp α C := by
  ext L φ
  refine (congrArg ((coherentNat.pair c hc C).app L) (he _ L φ)).trans (Subtype.ext ?_)
  funext r σ
  refine congrArg (· ≫ φ.1 r σ) (NatTrans.ext (funext fun q => ?_))
  ext x
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (congrArg (fun t => t.app q x.1) (h σ.left))
    refine congrArg ((c σ.left).app q) (Eq.trans ?_ (he _ q x.1).symm)
    exact Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ rfl))
  · rfl

end Cylinder

/-- Restriction of the coherent maps out of the families of intervals to the unit intervals is
homotopic to the identity. -/
noncomputable def contraction {n : ℕ} (C : NUpleSimplicialSpace.{w} n) :
    SSet.Homotopy (𝟙 (coherentNat (intervals n) C))
      (coherentNat.precomp ((intervals n).constAt (unit n (op (zeroIndex n)))) C) :=
  have hc (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K') :
      (intervals.{w} n).map g ▷ Δ[1] ≫ liftCylinder (IntN.contraction n K') =
        liftCylinder (IntN.contraction n K) ≫ (intervals n).map g := by
    ext L x
    exact congrArg ULift.up (congrArg (fun t => t.app L (lower x))
      (IntN.contraction_naturality n g).symm)
  { h := coherentNat.pair _ hc C
    h₀ := (comp_pair hc C (α := 𝟙 _) 0 (fun _ => SSet.ι₀) (fun _ _ _ => rfl) fun K =>
      congrArg SSet.uliftFunctor.{w, 0}.map (IntN.ι₀_contraction n K)).trans
        (coherentNat.precomp_id _ _)
    h₁ := comp_pair hc C 1 (fun _ => SSet.ι₁) (fun _ _ _ => rfl) fun K =>
      congrArg SSet.uliftFunctor.{w, 0}.map (IntN.ι₁_contraction n K)
    rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }

/-- A coherent map from the families of intervals is an object: evaluation at the unit intervals is
a weak homotopy equivalence. -/
theorem isWeakEquivalence_evalAt_unit {n : ℕ} (C : NUpleSimplicialSpace.{w} n) :
    IsWeakEquivalence (coherentNat.evalAt (F := intervals n) (G := C) (op (zeroIndex n))
      (unit n _)) := by
  let u : representable.{w} (zeroIndex n) ⟶ intervals n :=
    representable.desc (unit n (op (zeroIndex n)))
  let p : intervals n ⟶ representable.{w} (zeroIndex n) :=
    (intervals n).constAt (ULift.up (𝟙 _))
  have hup : u ≫ p = 𝟙 _ := by
    ext K L x
    exact congrArg ULift.up (funext fun i => Subsingleton.elim _ _)
  have hu : IsWeakEquivalence (coherentNat.precomp u C) := by
    refine isWeakEquivalence_of_homotopyInverse _ (coherentNat.precomp p C) ?_ ?_
    · rw [← coherentNat.precomp_comp]
      exact (HomotopyClass.mk_eq_of_homotopy (contraction C)).symm
    · rw [← coherentNat.precomp_comp, hup, coherentNat.precomp_id]
  exact (congrArg IsWeakEquivalence (coherentNat.precomp_evalAt u _ _)).mp
    (hu.comp (CellSanity.isWeakEquivalence_evalAt_representable (zeroIndex n) C))

/-- Homotopic maps to a simplicial set with only constant paths agree. -/
theorem eq_of_homotopy {X Z : SSet.{w}} (hZ : HasConstantPaths Z) {f g : X ⟶ Z}
    (H : SSet.Homotopy f g) : f = g := by
  have h := hZ.lift_const_comp_eq ((β_ Δ[1] X).hom ≫ H.h) (SSet.stdSimplex.obj₀Equiv.symm 0)
    (SSet.stdSimplex.obj₀Equiv.symm 1)
  simp only [← Category.assoc, lift_braiding_hom] at h
  exact H.h₀.symm.trans (h.trans H.h₁)

/-- In a target with only constant paths, a coherent map from the families of intervals takes all of
them to the same object. -/
theorem evalAt_intervals {n : ℕ} {C : NUpleSimplicialSpace.{w} n} {d : (Fin n → SimplexCategory)ᵒᵖ}
    (hC : HasConstantPaths (C.obj d)) (I : ((intervals.{w} n).obj d) _⦋0⦌) :
    coherentNat.evalAt (F := intervals n) (G := C) d I =
      coherentNat.evalAt (op (zeroIndex n)) (unit n _) ≫ C.map (toZero d.unop).op := by
  have h := eq_of_homotopy hC (homotopyPostcomp (contraction C)
    (coherentNat.evalAt (F := intervals n) (G := C) d I))
  rw [Category.id_comp, coherentNat.precomp_evalAt, PointedSanity.constAt_app_vertex] at h
  exact h.trans (coherentNat.evalAt_map (F := intervals n) (toZero d.unop).op hC (unit n _))

variable (m k : ℕ)

/-- The `m`-morphism of a pair. -/
noncomputable def cellOf (C : NUpleSimplicialSpace.{w} (m + k)) :
    liftedPairSpace m k C ⟶ C.obj (op (cellIndex (m + k) m)) :=
  hoPullback.fst _ _ ≫
    coherentNat.evalAt (F := representable (cellIndex (m + k) m)) _ (ULift.up (𝟙 _))

/-- The object of a pair. -/
noncomputable def objectOf (C : NUpleSimplicialSpace.{w} (m + k)) :
    liftedPairSpace m k C ⟶ C.core :=
  hoPullback.snd _ _ ≫ coherentNat.evalAt (op (zeroIndex _)) (unit (m + k) _)

/-- An `m`-fold endomorphism of `x`, as a pair with the object `x`. -/
noncomputable def ofEnd (C : NUpleSimplicialSpace.{w} (m + k)) (x : C.Obj) :
    kEnd m C x ⟶ liftedPairSpace m k C :=
  hoPullback.map (𝟙 _) (SSet.const (coherentNat.ofNatTrans ((intervals (m + k)).constAt x))) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (by
      rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, NUpleSimplicialSpace.comp_constAt]))

/-- The `m`-morphism of the pair of an endomorphism is the endomorphism. -/
theorem ofEnd_cellOf (C : NUpleSimplicialSpace.{w} (m + k)) (x : C.Obj) :
    ofEnd m k C x ≫ cellOf m k C = kEnd.toCell m C x :=
  (hoPullback.map_fst_assoc _ _ _ _ _ _).trans
    (congrArg (hoPullback.fst _ _ ≫ ·) (Category.id_comp _))

/-- The object of the pair of an endomorphism of `x` is `x`. -/
theorem ofEnd_objectOf (C : NUpleSimplicialSpace.{w} (m + k)) (x : C.Obj) :
    ofEnd m k C x ≫ objectOf m k C = SSet.const x :=
  (hoPullback.map_snd_assoc _ _ _ _ _ _).trans ((congrArg (hoPullback.snd _ _ ≫ ·)
    ((SSet.const_comp _ _).trans (congrArg SSet.const ((coherentNat.evalAt_ofNatTrans _ _ _).trans
      (PointedSanity.constAt_app_obj (intervals _) x _))))).trans (SSet.comp_const _ _))

/-- The pairs whose object is `x` are the `m`-fold endomorphisms of `x`. -/
theorem isPullback_ofEnd (C : NUpleSimplicialSpace.{w} (m + k)) (x : C.Obj) :
    IsPullback (ofEnd m k C x) (hoPullback.snd _ _) (hoPullback.snd _ _)
      (SSet.const (coherentNat.ofNatTrans ((intervals (m + k)).constAt x)) : Δ[0] ⟶ _) := by
  have ht : (SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt
      (representableBoundary.{w} (cellIndex (m + k) m)) x)) : Δ[0] ⟶ _) = SSet.const
        (coherentNat.ofNatTrans ((intervals (m + k)).constAt x)) ≫
          coherentNat.precomp (liftedBoundaryIntervals m k) C := by
    rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, NUpleSimplicialSpace.comp_constAt]
  refine ⟨⟨hoPullback.map_snd _ _ _ _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => hoPullback.mk (s.fst ≫ hoPullback.fst _ _) s.snd (s.fst ≫ hoPullback.path _ _)
      ?_ ?_) (fun s => ?_) (fun s => hoPullback.mk_snd _ _ _ _ _) fun s l h₁ h₂ => ?_⟩⟩
  · rw [Category.assoc, hoPullback.condition₀, Category.assoc]
  · rw [ht, ← Category.assoc, ← s.condition, Category.assoc, hoPullback.condition₁, Category.assoc]
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, ofEnd, hoPullback.map_fst, Category.comp_id, hoPullback.mk_fst]
    · rw [Category.assoc, ofEnd, hoPullback.map_snd, hoPullback.mk_snd_assoc]
      exact s.condition.symm
    · rw [Category.assoc, ofEnd, hoPullback.map_path, hoPullback.mk_path_assoc,
        CategoryTheory.Functor.map_id, Category.comp_id]
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [hoPullback.mk_fst, ← h₁, Category.assoc, ofEnd, hoPullback.map_fst, Category.comp_id]
    · rw [hoPullback.mk_snd, h₂]
    · rw [hoPullback.mk_path, ← h₁, Category.assoc, ofEnd, hoPullback.map_path,
        CategoryTheory.Functor.map_id, Category.comp_id]

/-- In an ordinary higher category all faces of the `m`-morphism of a pair are its object. -/
theorem cellOf_comp_map {C : NUpleSimplicialSpace.{w} (m + k)}
    {d : (Fin (m + k) → SimplexCategory)ᵒᵖ} (hC : HasConstantPaths (C.obj d))
    (a : ((representableBoundary.{w} (cellIndex (m + k) m)).obj d) _⦋0⦌) :
    cellOf m k C ≫ C.map (((representableBoundaryι.{w} (cellIndex (m + k) m)).app d).app (op ⦋0⦌)
        a).down.op = objectOf m k C ≫ C.map (toZero d.unop).op := by
  have h1 := coherentNat.evalAt_map (F := representable.{w} (cellIndex (m + k) m)) (G := C)
    (((representableBoundaryι.{w} (cellIndex (m + k) m)).app d).app (op ⦋0⦌) a).down.op hC
    (ULift.up (𝟙 (cellIndex (m + k) m)))
  have h2 : ((representable.{w} (cellIndex (m + k) m)).map
      (((representableBoundaryι.{w} (cellIndex (m + k) m)).app d).app (op ⦋0⦌) a).down.op).app
        (op ⦋0⦌) (ULift.up (𝟙 (cellIndex (m + k) m))) =
      ((representableBoundaryι.{w} (cellIndex (m + k) m)).app d).app (op ⦋0⦌) a :=
    ULift.ext _ _ (Category.comp_id (obj := Fin (m + k) → SimplexCategory) (X := d.unop)
      (Y := cellIndex (m + k) m) _)
  rw [h2] at h1
  refine (Category.assoc _ _ _).trans ((congrArg (hoPullback.fst _ _ ≫ ·) h1.symm).trans ?_)
  rw [← coherentNat.precomp_evalAt, hoPullback.condition₀_assoc]
  have h3 : ∀ i, hoPullback.path (coherentNat.precomp (representableBoundaryι _) C)
      (coherentNat.precomp (liftedBoundaryIntervals m k) C) ≫ pathSpace.ev _ i ≫
        coherentNat.evalAt d a =
      hoPullback.path _ _ ≫ (ihom Δ[1]).map (coherentNat.evalAt d a) ≫ pathSpace.ev _ i :=
    fun i => by rw [pathSpace.map_ev]
  rw [h3, hC.ev_eq 0 1, ← h3, ← hoPullback.condition₁_assoc, coherentNat.precomp_evalAt,
    evalAt_intervals hC]
  exact (Category.assoc _ _ _).symm

/-- An object with an `m`-fold endomorphism is a pair. -/
theorem exists_pair_of_point_kEnd {C : NUpleSimplicialSpace.{w} (m + k)} {x : C.Obj}
    {c : (C.obj (op (cellIndex (m + k) m))) _⦋0⦌}
    (h : ∃ v : Δ[0] ⟶ kEnd m C x, v ≫ kEnd.toCell m C x = SSet.const c) :
    ∃ v : Δ[0] ⟶ liftedPairSpace m k C,
      v ≫ objectOf m k C = SSet.const x ∧ v ≫ cellOf m k C = SSet.const c := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v ≫ ofEnd m k C x, (Category.assoc _ _ _).trans
    ((congrArg (v ≫ ·) (ofEnd_objectOf m k C x)).trans (SSet.comp_const _ _)),
    (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (ofEnd_cellOf m k C x)).trans hv)⟩

/-- In an ordinary higher category the pairs are the objects with an `m`-fold endomorphism. -/
theorem exists_pair_iff {C : NUpleSimplicialSpace.{w} (m + k)}
    (hC : ∀ d, HasConstantPaths (C.obj d)) (x : C.Obj)
    (c : (C.obj (op (cellIndex (m + k) m))) _⦋0⦌) :
    (∃ v : Δ[0] ⟶ liftedPairSpace m k C,
        v ≫ objectOf m k C = SSet.const x ∧ v ≫ cellOf m k C = SSet.const c) ↔
      ∃ v : Δ[0] ⟶ kEnd m C x, v ≫ kEnd.toCell m C x = SSet.const c := by
  refine ⟨?_, exists_pair_of_point_kEnd m k⟩
  rintro ⟨v, hx, hc⟩
  refine (PointedSanity.exists_point_kEnd_iff_boundary m C x hC c).2
    (NUpleDiscrete.hom_ext (P := (representableBoundaryPresheaf.{w}
      (cellIndex (m + k) m)).toFunctor) fun d a => ?_)
  have h := congrArg (v ≫ ·) (cellOf_comp_map m k (hC d) a)
  have h' := (SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) hc).symm.trans
    ((Category.assoc _ _ _).trans (h.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hx).trans (SSet.const_comp _ _))))))
  have h3 := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h'
  simp only [PointedSanity.const_app_vertex] at h3
  exact (PointedSanity.desc_app_vertex c d _).trans (h3.trans
    (PointedSanity.constAt_app_vertex (representableBoundary.{w} (cellIndex (m + k) m)) x d
      a).symm)

/-- The levels of the families of intervals are contractible. -/
theorem isWeakEquivalence_toUnit_intervals {n : ℕ} (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((intervals.{w} n).obj K)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.const (unit n K)) ?_
    (congrArg HomotopyClass.mk (toUnit_unique _ _))
  exact (HomotopyClass.mk_eq_of_homotopy
    { h := liftCylinder (IntN.contraction n K)
      h₀ := congrArg SSet.uliftFunctor.{w, 0}.map (IntN.ι₀_contraction n K)
      h₁ := congrArg SSet.uliftFunctor.{w, 0}.map (IntN.ι₁_contraction n K)
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }).symm

/-- In an `(∞, m + k)`-category the object of a pair may be taken to be an object itself: the pairs
of an object `x`, an `m`-morphism `η` and a path from the boundary of `η` to the constant boundary
at `x` are all pairs, up to weak homotopy equivalence. -/
theorem exists_isWeakEquivalence_objectPairs {C : NUpleSimplicialSpace.{w} (m + k)}
    (hC : IsCompleteNFoldSegal C) :
    ∃ f : hoPullback (coherentNat.precomp (representableBoundaryι (cellIndex (m + k) m)) C)
        (constants (representableBoundary (cellIndex (m + k) m)) C) ⟶ liftedPairSpace m k C,
      IsWeakEquivalence f ∧ f ≫ cellOf m k C = hoPullback.fst _ _ ≫
        coherentNat.evalAt (F := representable (cellIndex (m + k) m)) _ (ULift.up (𝟙 _)) ∧
        f ≫ objectOf m k C = hoPullback.snd _ _ := by
  have hK (K) : SSet.KanComplex (C.obj K) := hC.2.1 K.unop
  have hN (A : NUpleSimplicialSpace.{w} (m + k)) : SSet.KanComplex (coherentNat A C) :=
    coherentNat.kanComplex_of_kanComplex hK
  have : SSet.KanComplex C.core := hK _
  have := hN (representable (cellIndex (m + k) m))
  have := hN (representableBoundary (cellIndex (m + k) m))
  have := hN (intervals (m + k))
  have hf : coherentNat.precomp (representableBoundaryι (cellIndex (m + k) m)) C ≫ 𝟙 _ =
      𝟙 _ ≫ coherentNat.precomp (representableBoundaryι (cellIndex (m + k) m)) C := by
    rw [Category.comp_id, Category.id_comp]
  have hg : constants (representableBoundary (cellIndex (m + k) m)) C ≫ 𝟙 _ =
      constants (intervals (m + k)) C ≫ coherentNat.precomp (liftedBoundaryIntervals m k) C :=
    (Category.comp_id _).trans (constants_precomp _ C).symm
  refine ⟨hoPullback.map (𝟙 _) (constants (intervals (m + k)) C) (𝟙 _) hf hg,
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_constants isWeakEquivalence_toUnit_intervals hK)
        (isWeakEquivalence_id _) _ _, ?_, ?_⟩
  · exact (hoPullback.map_fst_assoc _ _ _ _ _ _).trans
      (congrArg (hoPullback.fst _ _ ≫ ·) (Category.id_comp _))
  · refine (hoPullback.map_snd_assoc _ _ _ _ _ _).trans ((congrArg (hoPullback.snd _ _ ≫ ·)
      ((Category.assoc _ _ _).trans ?_)).trans (Category.comp_id _))
    refine (congrArg ((cobar.unit C).app _ ≫ ·) ((coherentNat.precomp_evalAt _ _ _).trans
      (congrArg (coherentNat.evalAt _) ?_))).trans (cobar.unit_eval C _)
    exact congrArg (fun t => ULift.up (Quiver.Hom.op t)) (funext fun i => Subsingleton.elim _ _)

/-- For `m = 0` the pairs are the pairs of objects, for every target. -/
theorem isWeakEquivalence_lift_objectOf_cellOf (C : NUpleSimplicialSpace.{w} (0 + k)) :
    IsWeakEquivalence (lift (objectOf 0 k C) (cellOf 0 k C)) := by
  let f := coherentNat.precomp (representableBoundaryι (cellIndex (0 + k) 0)) C
  let g := coherentNat.precomp (liftedBoundaryIntervals 0 k) C
  have hZ {K : SSet.{w}} (φ ψ : K ⟶ coherentNat (representableBoundary (cellIndex (0 + k) 0)) C) :
      φ = ψ := PointedSanity.coherentNat_cellBoundary_zero_hom_ext φ ψ
  have hP {K : SSet.{w}} (φ ψ : K ⟶ pathSpace (coherentNat (representableBoundary
      (cellIndex (0 + k) 0)) C)) : φ = ψ := MonoidalClosed.uncurry_injective (hZ _ _)
  have : IsIso (lift (hoPullback.snd f g) (hoPullback.fst f g)) :=
    ⟨hoPullback.mk (snd _ _) (fst _ _) (fst _ _ ≫ g ≫ pathSpace.const _) (hZ _ _) (hZ _ _),
      hoPullback.hom_ext (by simp) (by simp) (hP _ _),
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩
  have h := (isWeakEquivalence_of_isIso (lift (hoPullback.snd f g) (hoPullback.fst f g))).comp
    (((isWeakEquivalence_evalAt_unit C).tensor_right _).comp
      ((CellSanity.isWeakEquivalence_evalAt_representable (cellIndex (0 + k) 0) C).tensor_left _))
  rwa [lift_whiskerRight_assoc, lift_whiskerLeft] at h

/-- In a set `S`, as an `(∞, m + k)`-category, the pairs for `0 < m` are the elements of `S` with
their identities. -/
theorem exists_pair_const_iff (hm : 0 < m) (S : Type w) (x c : S) :
    (∃ v : Δ[0] ⟶ liftedPairSpace m k (NUpleSimplicialSpace.const (m + k) (discrete.obj S)),
        v ≫ objectOf m k _ = SSet.const x ∧ v ≫ cellOf m k _ = SSet.const c) ↔ c = x := by
  let C := NUpleSimplicialSpace.const (m + k) (discrete.obj S)
  refine ⟨?_, fun h => h ▸ exists_pair_of_point_kEnd m k (PointedSanity.exists_point_kEnd_id m C c)⟩
  rintro ⟨v, hx, hc⟩
  obtain ⟨a⟩ := PointedSanity.exists_vertex_cellBoundary.{w} (N := m + k) (by omega) hm
    (op (zeroIndex _))
  have h : cellOf m k C = objectOf m k C := (Category.comp_id _).symm.trans
    ((cellOf_comp_map m k (C := C) (hasConstantPaths_discrete _) a).trans (Category.comp_id _))
  exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv
    (hc.symm.trans ((congrArg (v ≫ ·) h).trans hx))).trans (SSet.yonedaEquiv_const _))

/-- In the `m`-fold delooping of a commutative monoid every element, as an `m`-morphism, belongs to
a pair. -/
theorem exists_pair_bar (A : Type w) [AddCommMonoid A] (x : (bar m A).Obj)
    (c : ((bar m A).obj (op (cellIndex m m))) _⦋0⦌) :
    ∃ v : Δ[0] ⟶ liftedPairSpace m 0 (bar m A),
      v ≫ objectOf m 0 (bar m A) = SSet.const x ∧ v ≫ cellOf m 0 (bar m A) = SSet.const c :=
  exists_pair_of_point_kEnd m 0 (PointedSanity.exists_point_kEnd_bar m A x c)

/-- In the external product of two simplicial sets `X` and `Y` the pairs for `m = 1` are the loops
of `X` at a vertex `x`, with a vertex `y` of `Y`. -/
theorem exists_pair_externalProduct_iff (X Y : SSet.{w}) (x : X _⦋0⦌) (y : Y _⦋0⦌) (a : X _⦋1⦌)
    (y' : Y _⦋0⦌) :
    (∃ v : Δ[0] ⟶ liftedPairSpace 1 1 (PointedSanity.externalProduct X Y),
        v ≫ objectOf 1 1 _ = SSet.const (x, y) ∧ v ≫ cellOf 1 1 _ = SSet.const (a, y')) ↔
      X.δ 1 a = x ∧ X.δ 0 a = x ∧ y' = y :=
  (exists_pair_iff 1 1 (PointedSanity.hasConstantPaths_externalProduct X Y) _ _).trans
    (PointedSanity.exists_point_kEnd_one_externalProduct_iff X Y x y a y')

/-- The inclusion of the lifted empty tangles. -/
noncomputable abbrev empty : intervals.{w} (m + k) ⟶ Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0} :=
  Functor.whiskerRight (Tang.empty 0 m k) SSet.uliftFunctor.{w, 0}

/-- The endomorphism of a functor is its value at the lifted point. -/
theorem liftedEvPair_cellOf (C : NUpleSimplicialSpace.{w} (m + k)) :
    liftedEvPair m k C ≫ cellOf m k C = functorCategory.toMap _ C ≫ coherentNat.evalAt
      (F := Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0}) _ (ULift.up (Tang.point 0 m k)) := by
  refine (Category.assoc _ _ _).trans (congrArg (functorCategory.toMap _ C ≫ ·)
    ((hoPullback.lift_fst_assoc _ _).trans ((coherentNat.precomp_evalAt _ _ _).trans
      (congrArg (coherentNat.evalAt _) ?_))))
  exact CellSanity.evalId_desc (C := Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0})
    (ULift.up (Tang.point 0 m k))

/-- The object of a functor is its value at the lifted empty tangle. -/
theorem liftedEvPair_objectOf (C : NUpleSimplicialSpace.{w} (m + k)) :
    liftedEvPair m k C ≫ objectOf m k C = functorCategory.toMap _ C ≫ coherentNat.evalAt _
      (((empty m k).app (op (zeroIndex _))).app (op ⦋0⦌) (unit (m + k) _)) :=
  (Category.assoc _ _ _).trans (congrArg (functorCategory.toMap _ C ≫ ·)
    ((hoPullback.lift_snd_assoc _ _).trans (coherentNat.precomp_evalAt _ _ _)))

/-- The endomorphism of a map `F` is the image of the lifted point. -/
theorem cellOf_liftedEvPair_functorOf {C : NUpleSimplicialSpace.{w} (m + k)}
    (F : Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0} ⟶ C) :
    (cellOf m k C).app (op ⦋0⦌) ((liftedEvPair m k C).app (op ⦋0⦌) (functorOf F)) =
      (F.app (op (cellIndex (m + k) m))).app (op ⦋0⦌) (ULift.up (Tang.point 0 m k)) :=
  (congrArg (fun t => t.app (op ⦋0⦌) (functorOf F)) (liftedEvPair_cellOf m k C)).trans
    ((congrArg _ (toMap_functorOf F)).trans (coherentNat.evalAt_ofNatTrans _ _ _))

/-- The object of a map `F` is the image of the lifted empty tangle. -/
theorem objectOf_liftedEvPair_functorOf {C : NUpleSimplicialSpace.{w} (m + k)}
    (F : Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0} ⟶ C) :
    (objectOf m k C).app (op ⦋0⦌) ((liftedEvPair m k C).app (op ⦋0⦌) (functorOf F)) =
      (F.app (op (zeroIndex _))).app (op ⦋0⦌)
        (((empty m k).app (op (zeroIndex _))).app (op ⦋0⦌) (unit (m + k) _)) :=
  (congrArg (fun t => t.app (op ⦋0⦌) (functorOf F)) (liftedEvPair_objectOf m k C)).trans
    ((congrArg _ (toMap_functorOf F)).trans (coherentNat.evalAt_ofNatTrans _ _ _))

/-- The pair of a functor that is constant at `x` on the empty tangles is its value at the origin,
an endomorphism of `x`. -/
theorem comp_liftedEvPair_eq (C : NUpleSimplicialSpace.{w} (m + k)) (x : C.Obj) {K : SSet.{w}}
    (Z : K ⟶ (functorCategory (Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0}) C).core)
    (h : (Z ≫ functorCategory.toMap _ C) ≫ coherentNat.precomp (empty m k) C =
      SSet.stdSimplex.isTerminalObj₀.from K ≫
        SSet.const (coherentNat.ofNatTrans ((intervals (m + k)).constAt x))) :
    Z ≫ liftedEvPair m k C = hoPullback.lift h ≫ liftedEvOrigin m k C x ≫ ofEnd m k C x := by
  have key {X Y X' : SSet.{w}} {a a' : K ⟶ X} {b b' : K ⟶ Y} {f : X ⟶ X'} {g : Y ⟶ X'}
      (h : a ≫ f = b ≫ g) (h' : a' ≫ f = b' ≫ g) (ha : a = a') (hb : b = b') :
      hoPullback.lift h = hoPullback.lift h' := by subst ha hb; rfl
  refine (Category.assoc _ _ _).symm.trans ((hoPullback.comp_lift _ _).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [liftedEvOrigin, pointedMapSpace.map, hoPullback.lift_map, ofEnd, hoPullback.lift_map]
  refine key _ _ (Category.comp_id _).symm (h.trans ?_)
  rw [Category.comp_id]

/-- Counting the points of the tangles of dimension zero, each with the weight `c` in a commutative
monoid, is a functor to the `m`-fold delooping of the monoid, and its pair is the object of the
delooping with the endomorphism `c`. -/
theorem exists_pair_countPoints (M : Type) [AddCommMonoid M] (c : M) :
    ∃ Z : (functorCategory (Tang 0 m 0 ⋙ SSet.uliftFunctor.{w, 0})
        (underlyingEm m ((gammaConst 0).obj (AddCommMonCat.of M)) ⋙
          SSet.uliftFunctor.{w, 0})).Obj,
      (objectOf m 0 _).app (op ⦋0⦌) ((liftedEvPair m 0 _).app (op ⦋0⦌) Z) =
          ULift.up (MonoidalFunctorsSanity.zeroObj m M) ∧
        (cellOf m 0 _).app (op ⦋0⦌) ((liftedEvPair m 0 _).app (op ⦋0⦌) Z) =
          ULift.up fun _ => c := by
  obtain ⟨f, hf, hc⟩ := TangleOriginSanity.exists_countPoints m M c
  refine ⟨functorOf (Functor.whiskerRight f SSet.uliftFunctor.{w, 0}),
    (objectOf_liftedEvPair_functorOf m 0 _).trans (congrArg ULift.up ?_),
    (cellOf_liftedEvPair_functorOf m 0 _).trans (congrArg ULift.up hc)⟩
  exact (congrArg (fun t => (t.app (op (zeroIndex (m + 0)))).app (op ⦋0⦌)
    (IntN.unit (m + 0) (op (zeroIndex (m + 0))))) hf).trans (PointedSanity.constAt_app_obj _ _ _)

section LowestUniverse

/-- In the lowest universe the lift of an `n`-uple simplicial space is isomorphic to it. -/
def upIso {n : ℕ} (A : NUpleSimplicialSpace.{0} n) : A ≅ A ⋙ SSet.uliftFunctor.{0, 0} :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Equiv.ulift.symm.toIso) fun _ => rfl)
    fun _ => rfl

/-- In the lowest universe the pairs and the pair of a functor are those for small targets. -/
theorem exists_iso_pairSpace (C : NUpleSimplicialSpace.{0} (m + k)) :
    ∃ e : liftedPairSpace m k C ≅ pairSpace m k C, liftedEvPair m k C ≫ e.hom =
      coherentNat.precomp ((upIso (Tang 0 m k)).hom ▷ _) C ≫ evPair m k C := by
  let i := upIso (IntN (m + k))
  have hf {X Y : SSet.{0}} (f : X ⟶ Y) : f ≫ 𝟙 Y = 𝟙 X ≫ f := by
    rw [Category.comp_id, Category.id_comp]
  have hi : coherentNat.precomp (liftedBoundaryIntervals m k) C ≫ 𝟙 _ =
      coherentNat.precomp i.hom C ≫ coherentNat.precomp (boundaryIntervals m k) C :=
    (Category.comp_id _).trans (coherentNat.precomp_comp (boundaryIntervals m k) i.hom C)
  refine ⟨⟨hoPullback.map (𝟙 _) (coherentNat.precomp i.hom C) (𝟙 _) (hf _) hi,
    hoPullback.map (𝟙 _) (coherentNat.precomp i.inv C) (𝟙 _) (hf _)
      ((Category.comp_id _).trans (coherentNat.precomp_comp (liftedBoundaryIntervals m k) i.inv C)),
    ?_, ?_⟩, ?_⟩
  · rw [hoPullback.map_comp]
    simp only [← coherentNat.precomp_comp, i.inv_hom_id, coherentNat.precomp_id, Category.comp_id,
      hoPullback.map_id]
  · rw [hoPullback.map_comp]
    simp only [← coherentNat.precomp_comp, i.hom_inv_id, coherentNat.precomp_id, Category.comp_id,
      hoPullback.map_id]
  · have h : coherentNat.precomp ((upIso (Tang 0 m k)).hom ▷ _) C ≫ functorCategory.toMap _ C =
        functorCategory.toMap _ C ≫ coherentNat.precomp (upIso (Tang 0 m k)).hom C :=
      (coherentNat.precomp_comp _ _ C).symm.trans (coherentNat.precomp_comp _ _ C)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))))
    refine congrArg (functorCategory.toMap _ C ≫ ·) ((hoPullback.lift_map _ _ _ _ (hf _) hi).trans
      (Eq.trans ?_ (hoPullback.comp_lift _ _).symm))
    congr 1

/-- The ordered set `{0 < 1}` has two pairs for `m = 1`, the two objects with their identities. -/
theorem card_π₀_liftedPairSpace_one_zero :
    Nat.card (SSet.π₀ (liftedPairSpace 1 0 (HigherFusion.BoolOrder.catSpace (Fin 2)))) = 2 := by
  obtain ⟨e, -⟩ := exists_iso_pairSpace 1 0 (HigherFusion.BoolOrder.catSpace (Fin 2))
  exact (Nat.card_congr (SSet.π₀Functor.mapIso e).toEquiv).trans card_π₀_pairSpace_one_zero

end LowestUniverse

end TanglePairsSanity

end StandardForms.AnySize
