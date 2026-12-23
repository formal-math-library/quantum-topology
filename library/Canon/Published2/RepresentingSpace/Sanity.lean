/-
Tests for the representing space of a sheaf on the smooth manifolds.
-/
import Canon.Lemmas.SSet.RealizationComponents
import Canon.Published2.Concordance.Sanity
import Canon.Published2.RepresentingSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for the representing space of a sheaf

* The extended simplices are those of the smooth singular complex (`chart_map`).
* Two elements over a point are the ends of an edge exactly when they are concordant
  (`exists_edge_iff`), so the path components of the representing space are the concordance classes
  of the elements over a point (`exists_vertices`).
* The representing space of the smooth maps to a manifold has a map to this manifold
  (`exists_toManifold`).
-/

noncomputable section

namespace Published2.RepresentingSpace.Sanity

open CategoryTheory Concordance Opposite Simplicial
open scoped Manifold ContDiff

universe w

/-- In affine coordinates the maps of the extended simplices are those of the smooth singular
complex. -/
theorem chart_map {m l : SimplexCategory} (θ : m ⟶ l) (t : ExtendedSimplex m.len) :
    ExtendedSimplex.chart l.len ((extendedSimplices.map θ).1 t) =
      ((ExtendedSimplex.cosimplicial.map θ).1 ⟨ExtendedSimplex.chart m.len t, trivial⟩).1 := by
  change _ = ExtendedSimplex.chart l.len (ExtendedSimplex.map θ.toOrderHom
    ((ExtendedSimplex.chart m.len).symm (ExtendedSimplex.chart m.len t)))
  rw [Homeomorph.symm_apply_apply]
  rfl

variable (F : Baseᵒᵖ ⥤ Type w)

/-! ### Edges and concordance -/

/-- The point, as an extended simplex. -/
private abbrev point : Base :=
  extendedSimplices.obj ⦋0⦌

/-- The product of the point with the real line. -/
private abbrev line : Base :=
  ⟨⟨point.obj.E × ℝ, ModelProd point.obj.H ℝ, point.obj.I.prod 𝓘(ℝ, ℝ), point.obj.M × ℝ⟩⟩

/-- A point of the real line. -/
private def section_ (a : ℝ) : point ⟶ line :=
  (⟨fun x => (x, a), contMDiff_id.prodMk contMDiff_const⟩ :
    C^∞⟮𝓡 0, ExtendedSimplex 0; (𝓡 0).prod 𝓘(ℝ, ℝ), ExtendedSimplex 0 × ℝ⟯)

/-- The projection of the line to the point. -/
private def proj : line ⟶ point :=
  ContMDiffMap.fst

/-- The extended simplex of dimension one is a line, with the coordinate `t 1`. -/
private def toLine : extendedSimplices.obj ⦋1⦌ ⟶ line :=
  (⟨fun t => (⟨1, by simp⟩, t.1 1), contMDiff_const.prodMk
      ((EuclideanSpace.proj (0 : Fin 1)).contDiff.contMDiff.comp (contMDiff_chart 1))⟩ :
    C^∞⟮𝓡 1, ExtendedSimplex 1; (𝓡 0).prod 𝓘(ℝ, ℝ), ExtendedSimplex 0 × ℝ⟯)

/-- A smooth map from the line to the extended simplex, constant near both ends. -/
private def ofLine : line ⟶ extendedSimplices.obj ⦋1⦌ :=
  (⟨fun q => (ExtendedSimplex.chart 1).symm
      (.toLp 2 fun _ => Real.smoothTransition (3 * q.2 - 1)), (contMDiff_chart_symm 1).comp
        (ContMDiff.comp (I' := 𝓘(ℝ, ℝ)) (g := fun r : ℝ => WithLp.toLp 2 fun _ : Fin 1 =>
          Real.smoothTransition (3 * r - 1)) (ContDiff.contMDiff
            (contDiff_euclidean.2 fun _ => Real.smoothTransition.contDiff.comp
              ((contDiff_const.mul contDiff_id).sub contDiff_const))) contMDiff_snd)⟩ :
    C^∞⟮(𝓡 0).prod 𝓘(ℝ, ℝ), ExtendedSimplex 0 × ℝ; 𝓡 1, ExtendedSimplex 1⟯)

/-- Pullbacks of elements along composites. -/
private theorem map_map {X Y Z : Base} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (s : F.obj (op Z)) :
    F.map φ.op (F.map ψ.op s) = F.map (φ ≫ ψ).op s := by
  simp

/-- The extended simplex of dimension zero is a point. -/
private theorem eq_point (x y : ExtendedSimplex 0) : x = y := by
  refine Subtype.ext (funext fun i : Fin 1 => ?_)
  obtain rfl := Subsingleton.elim i 0
  simpa using x.2.trans y.2.symm

/-- The ends of the extended simplex. -/
private theorem face_apply (i : Fin 2) (x : ExtendedSimplex 0) :
    (ExtendedSimplex.map (SimplexCategory.δ i).toOrderHom x).1 1 = if i = 0 then 1 else 0 := by
  have hx : x.1 0 = 1 := by simpa using x.2
  refine (FunOnFinite.linearMap_apply_apply _ _ _ _ _).trans
    ((Finset.sum_filter _ _).trans ((Fin.sum_univ_one _).trans ?_))
  fin_cases i
  exacts [(if_pos rfl).trans hx, if_neg (by decide)]

private theorem face_toLine (i : Fin 2) :
    extendedSimplices.map (SimplexCategory.δ i) ≫ toLine = section_ (if i = 0 then 1 else 0) := by
  exact ContMDiffMap.ext fun x => Prod.ext (eq_point _ _) (face_apply i x)

private theorem ofLine_apply (i : Fin 2) {q : ExtendedSimplex 0 × ℝ}
    (h : Real.smoothTransition (3 * q.2 - 1) = if i = 0 then 1 else 0) :
    ofLine.1 q = ExtendedSimplex.map (SimplexCategory.δ i).toOrderHom q.1 := by
  refine (ExtendedSimplex.chart 1).toEquiv.symm_apply_eq.2 (PiLp.ext fun j => ?_)
  obtain rfl := Subsingleton.elim j 0
  exact h.trans (face_apply i q.1).symm

/-- Two elements over a point are the ends of an edge exactly when they are concordant. -/
theorem exists_edge_iff (s t : F.obj (op (extendedSimplices.obj ⦋0⦌))) :
    (∃ e : (simplicialSet F) _⦋1⦌, (simplicialSet F).δ 1 e = s ∧ (simplicialSet F).δ 0 e = t) ↔
      IsConcordant F s t := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    have key (i : Fin 2) (U : TopologicalSpace.Opens line.obj.M)
        (hU : ∀ q ∈ U, Real.smoothTransition (3 * q.2 - 1) = if i = 0 then 1 else 0)
        {A : Set line.obj.M} (hA : A ⊆ U) : AgreeNear F (X := line) A (F.map ofLine.op e)
          (F.map proj.op (F.map (extendedSimplices.map (SimplexCategory.δ i)).op e)) := by
      let V : Base := ⟨line.obj.ofOpens U⟩
      let j : V ⟶ line := (⟨Subtype.val, contMDiff_subtype_val⟩ : C^∞⟮line.obj.I, U; _, line.obj.M⟯)
      have h : j ≫ ofLine = j ≫ proj ≫ extendedSimplices.map (SimplexCategory.δ i) :=
        ContMDiffMap.ext fun q => ofLine_apply i (hU q.1 q.2)
      exact ⟨U, hA, (map_map F j ofLine e).trans ((congrArg (fun f : V ⟶ _ => F.map f.op e) h).trans
        ((map_map F j _ e).symm.trans (congrArg (F.map j.op) (map_map F proj _ e).symm)))⟩
    refine ⟨F.map ofLine.op e,
      key 1 ⟨Prod.snd ⁻¹' Set.Iio (1 / 3 : ℝ), isOpen_Iio.preimage continuous_snd⟩
        (fun q hq => Real.smoothTransition.zero_of_nonpos ?_) fun q hq => ?_,
      key 0 ⟨Prod.snd ⁻¹' Set.Ioi (2 / 3 : ℝ), isOpen_Ioi.preimage continuous_snd⟩
        (fun q hq => Real.smoothTransition.one_of_one_le ?_) fun q hq => ?_⟩
    · linarith [show q.2 < 1 / 3 from hq]
    · exact (show q.2 ≤ 0 from hq).trans_lt (by norm_num)
    · linarith [show 2 / 3 < q.2 from hq]
    · exact (show (2 / 3 : ℝ) < 1 by norm_num).trans_le (show 1 ≤ q.2 from hq)
  · rintro ⟨r, h0, h1⟩
    have key (i : Fin 2) (u : F.obj (op point)) {A : Set line.obj.M}
        (h : AgreeNear F (X := line) A r (F.map proj.op u))
        (hA : ∀ x, (x, if i = 0 then 1 else 0) ∈ A) :
        (simplicialSet F).δ i (F.map toLine.op r) = u := by
      have h2 := Concordance.Sanity.AgreeNear.map h (section_ (if i = 0 then 1 else 0))
      have h3 := Concordance.Sanity.agreeNear_univ_iff.1
        (Concordance.Sanity.AgreeNear.mono h2 fun x _ => hA x)
      refine (map_map F (extendedSimplices.map (SimplexCategory.δ i)) toLine r).trans ?_
      rw [face_toLine]
      refine h3.trans ((map_map F _ proj u).trans ?_)
      exact F.map_id_apply _ u
    exact ⟨F.map toLine.op r, key 1 s h0 fun x => by simp, key 0 t h1 fun x => by simp⟩

/-! ### The representing space -/

/-- The path components of the representing space are the classes of the elements over a point
under the equivalence relation generated by concordance. -/
theorem exists_vertices :
    ∃ v : F.obj (op (extendedSimplices.obj ⦋0⦌)) → representingSpace F,
      (∀ s t, Joined (v s) (v t) ↔ Relation.EqvGen (IsConcordant F) s t) ∧
        ∀ p, ∃ s, Joined (v s) p := by
  have h : SSet.π₀Rel (X := simplicialSet F) = IsConcordant F := by
    ext s t
    exact Iff.trans ⟨fun ⟨e⟩ => ⟨e.edge, e.src_eq, e.tgt_eq⟩, fun ⟨e, h1, h0⟩ => ⟨⟨e, h1, h0⟩⟩⟩
      (exists_edge_iff F s t)
  exact ⟨(simplicialSet F).toTopVertex, fun s t => (SSet.joined_toTopVertex_iff _ _).trans
    ((SSet.π₀.mk_eq_mk_iff _ _).trans (h ▸ Iff.rfl)), SSet.exists_joined_toTopVertex⟩

/-- A smooth map on an extended simplex, restricted to the simplex. -/
private def restrict {X : Base} {n : SimplexCategory} (s : extendedSimplices.obj n ⟶ X) :
    C(stdSimplex ℝ (Fin (n.len + 1)), X.obj.M) :=
  ⟨fun t => s.1 ⟨t.1, t.2.2⟩, s.2.continuous.comp
    (continuous_subtype_val.subtype_mk fun t => t.2.2)⟩

private theorem map_restrict {X : Base} {m n : SimplexCategory} (θ : m ⟶ n)
    (s : extendedSimplices.obj n ⟶ X) : (TopCat.toSSet.obj (TopCat.of X.obj.M)).map θ.op
      ((TopCat.toSSetObjEquiv _ (op n)).symm (restrict s)) =
        (TopCat.toSSetObjEquiv _ (op m)).symm (restrict (extendedSimplices.map θ ≫ s)) := by
  refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun z => ?_)
  rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The restrictions are singular simplices. -/
private def toSingular (X : Base) :
    simplicialSet (yoneda.obj X) ⟶ TopCat.toSSet.obj (TopCat.of X.obj.M) where
  app n := ↾fun s => (TopCat.toSSetObjEquiv _ n).symm (restrict s)
  naturality m n θ := by
    ext s
    exact (map_restrict θ.unop s).symm

/-- The representing space of the smooth maps to a manifold has a map to this manifold, which is
each smooth map on its simplex. -/
theorem exists_toManifold (X : Base) :
    ∃ (c : ∀ l : ℕ, (extendedSimplices.obj ⦋l⦌ ⟶ X) →
        C(stdSimplex ℝ (Fin (l + 1)), representingSpace (yoneda.obj X)))
      (f : C(representingSpace (yoneda.obj X), X.obj.M)),
      (∀ p, ∃ l s t, c l s t = p) ∧ ∀ l s t, f (c l s t) = s.1 ⟨t.1, t.2.2⟩ := by
  let f := (sSetTopAdj.homEquiv _ _).symm (toSingular X)
  refine ⟨fun l s => SSet.toTopSimplexMap (X := simplicialSet (yoneda.obj X)) (n := ⦋l⦌) s, f.hom,
    fun p => ?_, fun l s t => ?_⟩
  · obtain ⟨n, x, z, h⟩ := SSet.exists_toTopSimplexMap_eq p
    exact ⟨n.len, x, z, h⟩
  · have h : sSetTopAdj.unit.app _ ≫ TopCat.toSSet.map f = toSingular X :=
      (Adjunction.homEquiv_unit sSetTopAdj _ _ f).symm.trans (Equiv.apply_symm_apply _ _)
    have h' := ConcreteCategory.congr_hom (congr_app h (op ⦋l⦌)) s
    exact (congr_arg (fun s => TopCat.toSSetObjEquiv _ _ s t) h').trans
      (DFunLike.congr_fun (Equiv.apply_symm_apply _ (restrict s)) t)

end Published2.RepresentingSpace.Sanity

end
