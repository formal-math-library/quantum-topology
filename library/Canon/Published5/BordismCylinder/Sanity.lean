import Canon.Bordism.Higher.ColouredPoint
import Canon.Bordism.Higher.Gamma.Sanity
import Canon.Lemmas.Checks.HigherBord.StabilisationMap
import Canon.Published5.BordismCylinder

/-!
# Tests for the cylinders of bordisms

The product with the cube of dimension `0` changes nothing, and each further dimension is a further
product with an interval.  A bordism is determined by its cylinder.  On the simplices of a single
bordism the map is that of the source, from the space of `n`-dimensional bordisms to the truncation
of the space of `(n + c)`-dimensional ones.  For `c = 1` it is, under the adjunction of extension
and truncation, the product with the open unit interval, and the stabilisation of framed bordisms
lies over it.

Examples: the cylinder of an open box is an open box, and that of the graph of an affine function is
the graph of the same function with one more variable.  Non-example: the graph of the last
coordinate over the unit cube is no cylinder.
-/

namespace Published5

namespace CylinderSanity

open CategoryTheory Opposite Simplicial HigherBord HigherCat

variable {n d l m r : ℕ}

/-- The tuple with one entry, a given family of bordisms. -/
def single {k : Fin d → ℕ} (σ : PBordSimplex r n d k l) : StablePBordTuple n d 1 k l :=
  ⟨(σ.I, fun _ => Total.toInf '' σ.M), ⟨⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩⟩

/-! ### The cylinder -/

/-- The product with the cube of dimension `0` changes nothing. -/
theorem cylinder_zero {k : Fin d → ℕ} (p : StablePBordTuple n d m k l) :
    cylinder 0 (k := k) p = p := by
  refine Subtype.ext (Prod.ext (funext fun i => withUnitIntervals_castAdd 0 (k := k) p.1.1 i)
    (funext fun β => Set.ext fun x => ?_))
  exact and_iff_left fun j => j.elim0

/-- The product with the cube of dimension `1` is the product with the open unit interval. -/
theorem cylinder_one {k : Fin (d + 1) → ℕ} (p : StablePBordTuple n d m (fun i => k i.castSucc) l) :
    cylinder 1 p = Checks.BordismProduct.tuple p := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => Set.ext fun x => ?_))
  · induction i using Fin.lastCases with
    | last =>
      exact (withUnitIntervals_natAdd 1 (k := k) p.1.1 0).trans (prodIntervals_last p.1.1).symm
    | cast i =>
      exact (withUnitIntervals_castAdd 1 (k := k) p.1.1 i).trans
        (prodIntervals_castSucc p.1.1 i).symm
  · exact and_congr_right fun _ => Fin.forall_fin_one

/-- The product with the cube of dimension `c + 1` is that with the cube of dimension `c`
followed by that with an interval. -/
theorem cylinder_succ (c : ℕ) {k : Fin (d + c + 1) → ℕ}
    (p : StablePBordTuple n d m (fun i => k (Fin.castAdd (c + 1) i)) l) :
    cylinder (c + 1) (k := k) p =
      cylinder 1 (k := k) (cylinder c (k := fun i => k i.castSucc) p) := by
  rw [cylinder_one]
  refine Subtype.ext (Prod.ext (prodIntervals_withUnitIntervals c p.1.1).symm
    (funext fun β => Set.ext fun x => ?_))
  exact (and_congr_right fun _ => Fin.forall_fin_succ').trans and_assoc.symm

/-- A bordism is determined by its cylinder. -/
theorem cylinder_injective (c : ℕ) (k : Fin (d + c) → ℕ) :
    Function.Injective (cylinder (n := n) (m := m) (l := l) c (k := k)) := by
  intro p q h
  have hI : withUnitIntervals c p.1.1 = withUnitIntervals c q.1.1 :=
    congrArg (fun e => e.1.1) h
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => Set.ext fun x => ?_))
  · have h' := congrFun hI (Fin.castAdd c i)
    rwa [withUnitIntervals_castAdd, withUnitIntervals_castAdd] at h'
  · let y : TotalInf (d + c) l := (x.1, Fin.append x.2.1 fun _ => 1 / 2, x.2.2)
    have hy : ∀ M : Set (TotalInf d l), y ∈ timesCube c M ↔ x ∈ M := fun M => by
      have : ((y.1, fun i => y.2.1 (Fin.castAdd c i), y.2.2) : TotalInf d l) = x :=
        Prod.ext rfl (Prod.ext (funext fun i => by simp only [y, Fin.append_left]) rfl)
      refine ⟨fun h => this ▸ h.1, fun h => ⟨this.symm ▸ h, fun j => ?_⟩⟩
      simp only [y, Fin.append_right]
      norm_num
    rw [← hy, ← hy]
    exact Set.ext_iff.1 (congrFun (congrArg (fun e => e.1.2) h) β) y

/-! ### The map to the truncation -/

/-- The map to the truncation, extended by a constant last direction, is the product with the open
unit interval. -/
theorem extension_cylinderMap (n d : ℕ) (m : ℕ) :
    (NUpleSimplicialSpace.extensionFunctor d).map ((cylinderMap n d 1).app m) ≫
        (NUpleSimplicialSpace.truncation.ι d).app ((PBordGamma (n + 1) (d + 1)).obj m) =
      (Checks.BordismProduct.map n d).app m := by
  ext K L p
  refine Eq.trans ?_ (cylinder_one (k := fun i => (K.unop i).len) p)
  refine (cylinder_reindex 1 (fun i => ((collapseLast d).app K.unop i).toOrderHom)
    (atTruncation 1 p)).symm.trans (congrArg (cylinder 1) ?_)
  refine (StablePBordTuple.reindex_comp _ _ _).trans ?_
  refine Eq.trans (congrArg (fun e => StablePBordTuple.reindex e p) (funext fun i => ?_))
    (StablePBordTuple.reindex_id p)
  have h : (collapseLast d).app K.unop i.castSucc ≫
      (eqToHom (appendZeroFunctor_comp_eval_castAdd d 1 i)).app ((initFunctor d).obj K.unop) =
        𝟙 _ := by
    change Fin.lastCases (motive := fun j => K.unop j ⟶
      (appendZeroFunctor d 1).obj ((initFunctor d).obj K.unop) j) _ _ i.castSucc ≫ _ = _
    rw [Fin.lastCases_castSucc, eqToHom_app]
    exact eqToHom_trans (X := K.unop i.castSucc) _ _
  exact congrArg SimplexCategory.Hom.toOrderHom h

/-- The total spaces of the entries of the image are the products with the open cube. -/
theorem total_cylinderMap (c : ℕ) {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K).obj L) (β : Fin m) :
    PBordGamma.total ((((cylinderMap n d c).app m).app K).app L p) β =
      timesCube c (PBordGamma.total p β) := by
  have key : ∀ (K' : Fin d → SimplexCategory) (h : ∀ i, K' i = K.unop i),
      (StablePBordTuple.reindex (fun i => (eqToHom (h i)).toOrderHom) p).1.2 β = p.1.2 β := by
    intro K' h
    obtain rfl : K' = K.unop := funext h
    exact congrArg (fun e : StablePBordTuple n d m _ _ => e.1.2 β) (StablePBordTuple.reindex_id p)
  refine congrArg (timesCube c) (Eq.trans ?_ (key _ fun i =>
    Functor.congr_obj (appendZeroFunctor_comp_eval_castAdd d c i) K.unop))
  exact congrArg (fun e => (StablePBordTuple.reindex e p).1.2 β)
    (funext fun i => congrArg SimplexCategory.Hom.toOrderHom (eqToHom_app _ K.unop))

/-- On the simplices of a single bordism this is the map of the source, from the `n`-dimensional
bordisms to the truncation of the `(n + c)`-dimensional ones: it sends `M` to `M × (0, 1)^c`, and in
the new directions the interval is the unit interval. -/
theorem exists_map_pBord (n c : ℕ) :
    ∃ (ψ : (PBordGamma n n).obj (1 : ℕ) ≅ PBord n n)
      (ψ' : (PBordGamma (n + c) (n + c)).obj (1 : ℕ) ≅ PBord (n + c) (n + c))
      (φ : PBord n n ⟶ (NUpleSimplicialSpace.truncation n c).obj (PBord (n + c) (n + c))),
      ψ.hom ≫ φ = (cylinderMap n n c).app (1 : ℕ) ≫
        (NUpleSimplicialSpace.truncation n c).map ψ'.hom ∧
      ∀ (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) (p : ((PBord n n).obj K).obj L),
        PBord.total ((φ.app K).app L p) = {x | (x.1, fun i => x.2.1 (Fin.castAdd c i), x.2.2) ∈
            PBord.total p ∧ ∀ j : Fin c, 0 < x.2.1 (Fin.natAdd n j) ∧ x.2.1 (Fin.natAdd n j) < 1} ∧
          ∀ (j : Fin c) i s, (PBord.intervals ((φ.app K).app L p) (Fin.natAdd n j)).a i s = 0 ∧
            (PBord.intervals ((φ.app K).app L p) (Fin.natAdd n j)).b i s = 1 := by
  obtain ⟨ψ, hψ⟩ := PBordGammaSanity.exists_iso_one n n
  obtain ⟨ψ', hψ'⟩ := PBordGammaSanity.exists_iso_one (n + c) (n + c)
  refine ⟨ψ, ψ', ψ.inv ≫ (cylinderMap n n c).app (1 : ℕ) ≫
    (NUpleSimplicialSpace.truncation n c).map ψ'.hom, ψ.hom_inv_id_assoc _, fun K L p => ?_⟩
  let q := (ψ.inv.app K).app L p
  have hq : PBordGamma.total q 0 = PBord.total p := by
    refine (hψ K L q).2.symm.trans (congrArg PBord.total ?_)
    exact congrArg (fun e => (e.app K).app L p) ψ.inv_hom_id
  obtain ⟨hI, hM⟩ := hψ' (op ((appendZeroFunctor n c).obj K.unop)) L
    ((((cylinderMap n n c).app (1 : ℕ)).app K).app L q)
  refine ⟨hM.trans ((total_cylinderMap c q 0).trans (congrArg (timesCube c) hq)), fun j i s => ?_⟩
  have h : PBord.intervals _ (Fin.natAdd n j) = IntSimplex.unit _ _ :=
    (congrFun hI (Fin.natAdd n j)).trans (withUnitIntervals_natAdd c
      (k := fun i => ((appendZeroFunctor n c).obj K.unop i).len) (atTruncation c q).1.1 j)
  exact ⟨congrFun (congrFun (congrArg IntSimplex.a h) i) s,
    congrFun (congrFun (congrArg IntSimplex.b h) i) s⟩

/-- The stabilisation of framed bordisms lies over the map to the truncation: the bordism under the
stabilisation of a framed bordism is the cylinder of the bordism under it. -/
theorem comp_forget_of_isStabilisation {ι : PBordFrGamma n n ⋙
    NUpleSimplicialSpace.extensionFunctor n ⟶ PBordFrGamma (n + 1) (n + 1)}
    (h : PBordFrGamma.IsStabilisation ι) (m : ℕ) :
    ι.app m ≫ (PBordFrGamma.forget (n + 1) (n + 1)).app m =
      (NUpleSimplicialSpace.extensionFunctor n).map
          ((PBordFrGamma.forget n n).app m ≫ (cylinderMap n n 1).app m) ≫
        (NUpleSimplicialSpace.truncation.ι n).app ((PBordGamma (n + 1) (n + 1)).obj m) := by
  rw [Functor.map_comp, Category.assoc, extension_cylinderMap]
  exact congrArg (fun e => e.app m) (Checks.BordismProduct.comp_forget h)

/-! ### Examples -/

/-- The cylinder of an open box is an open box: that of the point is the open cube. -/
theorem cylinder_box (c : ℕ) {k : Fin (d + c) → ℕ}
    (I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd c i)) l) :
    cylinder c (k := k) (single (PBordSimplex.box I)) =
      single (PBordSimplex.box (withUnitIntervals c I)) := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun x => ?_))
  change (_ ∈ Total.toInf '' _ ∧ _) ↔ x ∈ Total.toInf '' _
  rw [Total.toInf_image_zero, Total.toInf_image_zero]
  exact and_assoc.trans (and_congr_right fun _ => (mem_boxFamily_withUnitIntervals c I x.2).symm)

/-- The cylinder of a family of bordisms that is embedded in `ℝ^r × ℝ^d` is embedded in
`ℝ^r × ℝ^(d+1)`. -/
theorem cylinder_single {k : Fin (d + 1) → ℕ} (σ : PBordSimplex r n d (fun i => k i.castSucc) l) :
    cylinder 1 (single σ) = single (σ.prodInterval (k := k)) := by
  rw [cylinder_one]
  exact Subtype.ext (Prod.ext rfl (funext fun β =>
    (Checks.BordismProduct.toInf_image_prodInterval σ.M).symm))

/-- The cylinder of the graph of an affine function `f` on a box is the graph of the function
`(t, s) ↦ f t` on the product of the box with the unit interval. -/
theorem cylinder_graphBox {k : Fin (d + 2) → ℕ} (I : ∀ i : Fin (d + 1), IntSimplex (k i.castSucc) 0)
    (L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) (a : ℝ) :
    cylinder 1 (k := k) (single (PBordSimplex.graphBox I L a)) =
      single (PBordSimplex.graphBox (prodIntervals I)
        (L.comp (Pi.compRightL ℝ (fun _ => ℝ) Fin.castSucc)) a) := by
  rw [cylinder_single]
  refine Subtype.ext (Prod.ext rfl (funext fun β => congrArg (Total.toInf '' ·) ?_))
  ext x
  refine Iff.trans ?_ (and_congr_left fun _ => (mem_boxFamily_prodIntervals I x.2).symm)
  exact and_right_comm

/-- Not every bordism is a cylinder: the graph of the last coordinate `t ↦ t_d` over the unit cube
is none. -/
theorem cylinder_ne_graphBox (p : StablePBordTuple d d 1 (fun _ => 0) 0) :
    cylinder 1 (k := fun _ => 0) p ≠ single (PBordSimplex.graphBox
      (fun _ => IntSimplex.unitFamily 0 0) (ContinuousLinearMap.proj (Fin.last d)) 0) := by
  intro h
  let pt (t : ℝ) : Total 1 (d + 1) 0 :=
    (fun _ => 1 / 4, Fin.snoc (α := fun _ => ℝ) (fun _ => 1 / 2) t, ExtSimplex.vertex 0)
  have h1 (t : ℝ) : (pt t).toInf ∈ timesCube 1 (p.1.2 0) ↔ pt t ∈ (PBordSimplex.graphBox
      (fun _ => IntSimplex.unitFamily 0 0) (ContinuousLinearMap.proj (Fin.last d)) 0).M :=
    (Set.ext_iff.1 (congrFun (congrArg (fun e : StablePBordTuple _ _ 1 _ _ => e.1.2) h) 0) _).trans
      Total.toInf_injective.mem_set_image
  have h2 (t : ℝ) : (pt t).toInf ∈ timesCube 1 (p.1.2 0) ↔
      (extendZero 1 fun _ => 1 / 4, fun _ => 1 / 2, ExtSimplex.vertex 0) ∈ p.1.2 0 ∧
        t ∈ Set.Ioo (0 : ℝ) 1 := by
    have h3 (i : Fin d) : (pt t).2.1 i.castSucc = 1 / 2 :=
      Fin.snoc_castSucc (α := fun _ => ℝ) t (fun _ => 1 / 2) i
    have h4 : (pt t).2.1 (Fin.last d) = t := Fin.snoc_last (α := fun _ => ℝ) t fun _ => 1 / 2
    refine and_congr (iff_of_eq (congrArg (· ∈ p.1.2 0)
      (Prod.ext rfl (Prod.ext (funext h3) rfl)))) (Fin.forall_fin_one.trans ?_)
    exact iff_of_eq (congrArg (· ∈ Set.Ioo (0 : ℝ) 1) h4)
  have h3 : pt (1 / 4) ∈ (PBordSimplex.graphBox (fun _ => IntSimplex.unitFamily 0 0)
      (ContinuousLinearMap.proj (Fin.last d)) 0).M := by
    refine ⟨fun i => ?_, by norm_num [pt]⟩
    induction i using Fin.lastCases with
    | last => norm_num [pt, IntSimplex.unitFamily]
    | cast i => norm_num [pt, IntSimplex.unitFamily]
  have h4 := ((h1 (1 / 2)).1 ((h2 _).2 ⟨((h2 _).1 ((h1 _).2 h3)).1, by norm_num⟩)).2
  norm_num [pt] at h4

end CylinderSanity

end Published5
