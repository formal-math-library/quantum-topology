import Canon.Lemmas.FurtherNotions.AlexanderTrick
import Canon.Lemmas.StatementNotions.PLFields.CollarIntervals
import Canon.Lemmas.StatementNotions.PLFields.ExchangedPoints
import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms
import Canon.Lemmas.StatementNotions.PLFields.LabelledCells
import Canon.Lemmas.StatementNotions.PLFields.LinearFields
import Canon.Lemmas.StatementNotions.PLFields.PLPart
import Canon.Lemmas.StatementNotions.PLFields.Points
import Canon.Lemmas.StatementNotions.PLManifold.Interval
import Canon.Lemmas.StatementNotions.PLManifold.Square
import Canon.Lemmas.StatementNotions.PLProducts.MoebiusBand
import Canon.Lemmas.StatementNotions.PLProducts.OverBalls
import Canon.Lemmas.StatementNotions.PLTopology.Covers
import Canon.Models.StatementNotions.PLFields.Stretch
import Canon.Models.StatementNotions.PLFields.Wedge
import Canon.StatementNotions.PLFields
import Canon.StatementNotions.PLManifold.Sanity
import Canon.Lemmas.StatementNotions.PLFields.PointSets

/-!
# Tests for systems of fields

* The iterated degeneracy maps of simplices are pinched products, and so are their composites and
  the projections `Y × [0, 1]ᵐ → Y`.  Pinched products are piecewise linear and surjective.  Over a
  point they are the balls.  The fibres are balls, of full dimension over interior points, and over
  the ends of an interval they can be a segment and a point; in dimension two or more a product is
  not pinched over a single point.  Over a ball a pinched product embeds in the product of the ball
  with a vector space; the Möbius band does not embed in the product of its core with a line.
* A pinched product with an interval that embeds in `Y × ℝ` is determined by the set over which it
  is pinched.  Without pinching it is `Y × [0, 1]`; over a simplex the ones that are pinched over a
  face are the degeneracy maps; the square is a pinched product over an interval.
* Isotopies can be composed.  In dimension `0` only the identity is isotopic to the identity; on a
  ball these are the homeomorphisms that fix the boundary.
* The interval and the square have collaring homeomorphisms.  These take the fibres of the collar to
  arcs that end in `Y`, and move no other points than those on the fibres of the bicollar; a
  homeomorphism that does not preserve the fibres is none.  Every collar can be collapsed.  The
  bicollar is pinched over the boundary of `Y` and nowhere else.
* The continuous maps to a fixed space form a system of fields.  Collar maps make them constant
  along the collar: on the interval the function `t` is taken to `min (2 * t) 1`.  Extended isotopic
  maps are homotopic relative to the boundary and have the same values.  The exchange of two circles
  takes a field to one that is not extended isotopic to it.
* Finitely many labelled points in the interior of the manifolds of dimension `n` form a system of
  fields.  A point on a cut is a field that does not split along it.  Points with different labels
  are not isotopic.
* Countably many fields split along a common level of a piecewise-linear function.  Countable sets
  of points form a system of fields, so the levels along which a field does not split can be any
  countable set.
* The cell decompositions of the manifolds of dimension `1`, labelled by the objects and morphisms
  of a category with an involution that reverses the morphisms, form a system of fields.  Every
  morphism is a field on the interval.  Its direction counts.
* Constant maps do not form a system of fields.
* Restriction along maps that are not piecewise linear can be left out of every system.
* In every system, fields on disjoint unions are pairs, gluing is injective, and surjective up to
  extended isotopy, or up to small homeomorphisms.  Fields can be doubled.  There is one field on
  the empty manifold.  A collaring homeomorphism takes every field that restricts to the base of the
  collar to exactly one field, which contains it.  Extended isotopies keep the boundary value.
* The linear combinations of fields on a disjoint union, with given boundary value, are the tensor
  product of those on the summands.  Gluing is an injective linear map.
-/

noncomputable section

open scoped DirectSum Manifold TensorProduct

namespace PLBlob.PLFieldsSanity

open Set Filter Topology Function PLProducts FurtherNotions.PinchedProducts
open DefectTQFT (IsPiecewiseAffine)

variable {k n : ℕ}

/-! ### Pinched products -/

/-- **The iterated degeneracy maps of simplices are pinched products.** -/
theorem isProduct_map {k l : ℕ} {s : Fin (l + 1) →o Fin (k + 1)} (hs : Surjective s) (hk : k < l) :
    IsProduct (stdSimplex.map s : simplex l → simplex k) := by
  have hid (y : stdSimplex ℝ (Fin (k + 1))) : id '' univ ∈ 𝓝 y := by simp
  exact ⟨hk, fun y => ⟨s, y, hs, id, id, isPL_id, isPL_id, rfl, univ, univ_mem, isClosed_univ,
    injOn_id _, hid y, fun c _ => bijOn_id _⟩⟩

/-- The standard **degeneracy maps**, which add two consecutive coordinates, are pinched over the
face on which the sum is zero. -/
theorem isProduct_degeneracy {k : ℕ} (i : Fin (k + 1)) :
    IsProduct (stdSimplex.map i.predAbove : simplex (k + 1) → simplex k) ∧
      ∀ y : simplex k, (stdSimplex.map i.predAbove ⁻¹' {y}).Subsingleton ↔ y.1 i = 0 := by
  refine ⟨isProduct_map (s := i.predAboveOrderHom) i.predAbove_surjective k.lt_succ_self,
    fun y => (subsingleton_preimage_iff i.predAbove_surjective).trans ?_⟩
  have h (a : Fin (k + 1)) : (i.predAbove ⁻¹' {a}).Nontrivial ↔ a = i := by
    refine ⟨fun ⟨b, hb, c, hc, hbc⟩ => by_contra fun h => hbc ?_, ?_⟩
    · have h1 {b} (hb : i.predAbove b = a) : i.castSucc.succAbove a = b := by
        rw [← hb, Fin.succAbove_predAbove]
        rintro rfl
        exact h (hb.symm.trans i.predAbove_castSucc_self)
      exact (h1 hb).symm.trans (h1 hc)
    · rintro rfl
      exact ⟨_, a.predAbove_castSucc_self, _, a.predAbove_succ_self, a.castSucc_lt_succ.ne⟩
  simp [h]

/-- Composites of iterated degeneracy maps are pinched products. -/
theorem isProduct_map_comp {k l m : ℕ} {s : Fin (l + 1) →o Fin (k + 1)} (hs : Surjective s)
    {t : Fin (m + 1) →o Fin (l + 1)} (ht : Surjective t) (hk : k < m) :
    IsProduct (stdSimplex.map s ∘ stdSimplex.map t : simplex m → simplex k) := by
  have h' : stdSimplex.map (S := ℝ) (s.comp t) = stdSimplex.map s ∘ stdSimplex.map t :=
    funext fun x => (stdSimplex.map_comp_apply t s x).symm
  exact h' ▸ isProduct_map (s := s.comp t) (hs.comp ht) hk

/-- **Products with a cube** are pinched products. -/
theorem isProduct_prod {k m : ℕ} (hm : 0 < m) {Y : Manifold k} {E : Manifold (k + m)} {π : E → Y}
    (e : PLHomeo E.carrier (Y.carrier ×ˢ cube m)) (he : ∀ x, (e x).1.1 = π x) : IsProduct π := by
  refine ⟨Nat.lt_add_of_pos_right hm, fun y => ?_⟩
  obtain ⟨i, j, b, hi, hj, hy, hb, B, hB, hBc, hiB, hiB', h⟩ := exists_isDegeneracy_prod e y
  refine ⟨collapse k m, b, surjective_collapse k m, i, j, hi, hj, hy, B, hB, hBc, hiB, hiB',
    fun c hc => ?_⟩
  convert h c hc using 1
  exact ext fun x => Subtype.ext_iff.trans (by rw [← he]; rfl)

/-- Homeomorphisms of the total space do not matter. -/
theorem isProduct_comp {k l : ℕ} {Y : Manifold k} {E E' : Manifold l} {π : E → Y}
    (h : IsProduct π) (e : E'.Homeo E) : IsProduct (π ∘ e) := by
  refine ⟨h.1, fun y => ?_⟩
  obtain ⟨s, b, hs, i, j, hi, hj, hy, B, hB, hBc, hiB, hiB', h⟩ := h.2 y
  refine ⟨s, b, hs, i, e.symm ∘ j, hi, e.symm.isPL.comp hj, hy, B, hB, hBc, hiB, hiB',
    fun c hc => BijOn.comp (t := π ⁻¹' {i c}) ⟨fun x hx => ?_, (EquivLike.injective _).injOn,
      fun x hx => ⟨e x, hx, e.symm_apply_apply x⟩⟩ (h c hc)⟩
  show π (e (e.symm x)) = i c
  rwa [e.apply_symm_apply]

/-- **Pinched products are piecewise linear and surjective**: both follow from the local models. -/
theorem isPL_surjective_of_isProduct {l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y}
    (h : IsProduct π) : IsPL π ∧ Surjective π := by
  refine ⟨h.isPL, fun y => ?_⟩
  obtain ⟨s, b, hs, i, j, -, -, rfl, B, hB, -, -, -, hj⟩ := h.2 y
  obtain ⟨x, hx⟩ : ∃ x, stdSimplex.map s x = b := by
    refine ⟨stdSimplex.map (surjInv hs) b, ?_⟩
    rw [stdSimplex.map_comp_apply, (rightInverse_surjInv hs).id, stdSimplex.map_id_apply]
  exact ⟨j x, (hj b (mem_of_mem_nhds hB)).mapsTo hx⟩

/-- **The fibres of a pinched product are balls**, of dimension `l - k` over interior points and of
at most this dimension over boundary points. -/
theorem exists_isBall_fibre {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y}
    (h : IsProduct π) (y : Y) : ∃ (d : ℕ) (F : Manifold d) (f : F → E), F.IsBall ∧ IsPL f ∧
      Injective f ∧ range f = π ⁻¹' {y} ∧ d ≤ l - k ∧ (y ∉ Y.rim → d = l - k) := by
  obtain ⟨s, b, hs, i, j, hi, hj, rfl, B, hB, hBc, hiB, hiB', h⟩ := h.2 y
  have h := h b (mem_of_mem_nhds hB)
  obtain ⟨d, F, f, hF, hf, hfi, hr, hd, hd'⟩ := exists_ball_fibre hs b
  refine ⟨d, F, j ∘ f, hF, hj.comp hf, fun x z hxz => hfi (h.injOn (hr.subset (mem_range_self x))
    (hr.subset (mem_range_self z)) hxz), ?_, hd, fun hb => hd.eq_of_not_lt fun h => hb ?_⟩
  · exact (range_comp j f).trans ((congrArg (image j) hr).trans h.image_eq)
  · obtain ⟨a, -, ha⟩ := hd'.1 h
    exact (mem_rim_iff_of_injOn (L := simplex k) hi hB hBc hiB hiB').2
      (mem_rim_simplex_iff.2 ⟨a, ha⟩)

/-- **The fibres over the ends of an interval** can be of two kinds: there is a product with a
segment over one end and a point over the other.  So the degeneracy map depends on the fibre. -/
theorem exists_isProduct_segment_point : ∃ (E : Manifold 3) (π : E → interval), IsProduct π ∧
    (∃ f : interval → E, IsPL f ∧ Injective f ∧
      range f = π ⁻¹' {interval.mk 0 ⟨le_rfl, zero_le_one⟩}) ∧
    ∃ p, π ⁻¹' {interval.mk 1 ⟨zero_le_one, le_rfl⟩} = {p} :=
  Wedge.exists_isProduct_segment_point

/-- **A pinched product over a manifold of dimension two or more is not pinched over a single
point**, for instance at a corner: it would not look like a degeneracy map there. -/
theorem setOf_subsingleton_ne_singleton {k : ℕ} {Y : Manifold (k + 2)} {E : Manifold (k + 3)}
    {π : E → Y} (h : IsProduct π) (y : Y) : {z | (π ⁻¹' {z}).Subsingleton} ≠ {y} := by
  intro H
  obtain ⟨s, b, hs, i, j, -, -, rfl, B, hB, -, hiB, -, hj⟩ := h.2 y
  have key {c} (hc : c ∈ B) : i c = i b ↔ ∃ a, (s ⁻¹' {a}).Nontrivial ∧ c.1 a = 0 := by
    refine (Set.ext_iff.1 H (i c)).symm.trans (Iff.trans ?_ (subsingleton_preimage_iff hs))
    exact ⟨fun h x hx z hz => (hj c hc).injOn hx hz (h ((hj c hc).mapsTo hx) ((hj c hc).mapsTo hz)),
      fun h => (h.image j).anti (hj c hc).surjOn⟩
  obtain ⟨a, ha, hba⟩ := (key (mem_of_mem_nhds hB)).1 rfl
  obtain ⟨v, hva, hvb⟩ : ∃ v : stdSimplex ℝ (Fin (k + 3)), v a = 0 ∧ v ≠ b := by
    have h0 (r : Fin (k + 2)) : stdSimplex.vertex (S := ℝ) (a.succAbove r) a = 0 := by
      simp [(Fin.succAbove_ne a r).symm]
    by_cases hb : stdSimplex.vertex (a.succAbove 0) = b
    · exact ⟨_, h0 1, fun h => one_ne_zero
        (Fin.succAbove_right_injective (stdSimplex.vertex_injective (h.trans hb.symm)))⟩
    · exact ⟨_, h0 0, hb⟩
  let γ (t : Icc (0 : ℝ) 1) : stdSimplex ℝ (Fin (k + 3)) :=
    ⟨AffineMap.lineMap b.1 v.1 t.1, (convex_stdSimplex ℝ _).lineMap_mem b.2 v.2 t.2⟩
  have hγ : Continuous γ :=
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  have h0 : γ 0 = b := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  obtain ⟨t, ht, ht0⟩ := (((hγ.tendsto' 0 b h0).eventually hB).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have hta : (γ t).1 a = 0 := by
    show AffineMap.lineMap b.1 v.1 t.1 a = 0
    rw [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      show b.1 a = 0 from hba, show v.1 a = 0 from hva, smul_zero, smul_zero, add_zero]
  have h := hiB ht (mem_of_mem_nhds hB) ((key ht).2 ⟨a, ha, hta⟩)
  rcases AffineMap.lineMap_eq_left_iff.1 (congrArg Subtype.val h) with h | h
  exacts [hvb (Subtype.ext h.symm), ht0 (Subtype.ext h)]

/-- **The pinched products over a point** are the balls of positive dimension. -/
theorem isProduct_point_iff {m : ℕ} {E : Manifold m} :
    IsProduct (fun _ => point.mk : E → point) ↔ 0 < m ∧ E.IsBall := by
  constructor
  · intro h
    obtain ⟨_, F, f, ⟨e⟩, hf, hfi, hr, -, hd⟩ := exists_isBall_fibre h point.mk
    obtain rfl := hd id
    obtain ⟨e', -⟩ := PLTopology.exists_plHomeo_range hf hfi
    have hr : Subtype.val '' range f = E.carrier := by
      rw [hr, preimage_const_of_mem (mem_singleton _), image_univ, Subtype.range_coe]
    exact ⟨h.1, ⟨(PLHomeo.ofEq hr.symm).trans (e'.symm.trans e)⟩⟩
  · rintro ⟨hm, ⟨e⟩⟩
    obtain ⟨e'⟩ : (simplex m).IsBall := Polytope.isBall _
    have hs (b c : stdSimplex ℝ (Fin 1)) : b = c := Subsingleton.elim _ _
    refine ⟨hm, fun y => ⟨⟨fun _ => 0, monotone_const⟩, stdSimplex.vertex 0,
      fun a => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩, fun _ => point.mk, e.symm ∘ e',
      isPL_of_affine continuous_const (AffineMap.const ℝ _ 0) fun _ => rfl,
      e.symm.isPL.comp e'.isPL, point.eq _ _, univ, univ_mem, isClosed_univ,
      fun b _ c _ _ => hs b c, ?_, fun c _ => ?_⟩⟩
    · rw [image_univ, range_const, show ({point.mk} : Set point) = univ from
        eq_univ_of_forall fun _ => point.eq _ _]
      exact univ_mem
    · have h1 : stdSimplex.map (fun _ => 0) ⁻¹' {c} = (univ : Set (stdSimplex ℝ (Fin (m + 1)))) :=
        eq_univ_of_forall fun _ => hs _ _
      have h2 : (fun _ => point.mk : E → point) ⁻¹' {point.mk} = univ :=
        eq_univ_of_forall fun _ => rfl
      exact h1 ▸ h2 ▸ bijOn_univ.2 ((EquivLike.bijective e.symm).comp (EquivLike.bijective e'))

/-- **Over a ball** a pinched product embeds in the product of the ball with a vector space. -/
theorem exists_injOn_of_isBall {k l : ℕ} {Y : Manifold k} (hY : Y.IsBall) {E : Manifold l}
    {π : E → Y} (h : IsProduct π) : ∃ u : E → Fin (l - k) → ℝ,
      PL.IsPLMap 𝓘(ℝ, Fin (l - k) → ℝ) u ∧ ∀ y, InjOn u (π ⁻¹' {y}) :=
  exists_isPL_injOn_of_isBall hY fun y => let ⟨s, b, hs, h⟩ := h.2 y; ⟨s, b, hs, h⟩

/-- **The Möbius band is a pinched product** over its core, but it does not embed in the product of
the core with a line. -/
theorem isProduct_moebiusProj : IsProduct moebiusProj ∧ ¬∃ u : moebius → ℝ,
    PL.IsPLMap 𝓘(ℝ, ℝ) u ∧ ∀ y, InjOn u (moebiusProj ⁻¹' {y}) := by
  refine ⟨⟨one_lt_two, fun y => ?_⟩, fun ⟨u, hu, hu'⟩ => ?_⟩
  · obtain ⟨i, j, b, hi, hj, hy, -, h⟩ := exists_isDegeneracy_moebius y
    exact ⟨collapse 1 1, b, surjective_collapse 1 1, i, j, hi, hj, hy, h⟩
  · have hc : Continuous u := by
      have := IsPL.continuous (Q := univ) (f := fun x => ⟨u x, trivial⟩) hu
      exact continuous_subtype_val.comp this
    obtain ⟨x, y, hxy, hπ, hxy'⟩ := exists_moebiusProj_eq hc
    exact hxy (hu' _ hπ rfl hxy')

/-! ### Products with an interval -/

theorem isIntervalProduct_empty_iff {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y} :
    IsIntervalProduct ∅ π ↔
      ∃ e : PLHomeo E.carrier (Y.carrier ×ˢ Icc (0 : ℝ) 1), ∀ x, (e x).1.1 = π x := by
  have h : Y.carrier ×ˢ Icc (0 : ℝ) 1 = regionBelow fun _ : Y => 1 :=
    Set.ext fun p => ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
  have h1 : PL.IsPLMap 𝓘(ℝ, ℝ) fun _ : Y => (1 : ℝ) := isPL_of_affine (Q := univ)
    (f := fun _ : Y => ⟨(1 : ℝ), trivial⟩) continuous_const (AffineMap.const ℝ _ 1) fun _ => rfl
  constructor
  · intro hπ
    obtain ⟨e, he⟩ := hπ.exists_plHomeo h1 (fun _ h => h.elim) fun _ _ => one_pos
    exact ⟨e.trans (.ofEq h.symm), he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, h1, fun _ h => h.elim, fun _ _ => one_pos, e.trans (.ofEq h), he⟩

/-- **Products with an interval**: a pinched product that embeds in `Y × ℝ` and is not pinched is
`Y × [0, 1]`. -/
theorem exists_plHomeo_prod_iff {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y} :
    (IsProduct π ∧ (∃ u : E → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) u ∧ ∀ y, InjOn u (π ⁻¹' {y})) ∧
      ∀ y, (π ⁻¹' {y}).Nontrivial) ↔
      ∃ e : PLHomeo E.carrier (Y.carrier ×ˢ Icc (0 : ℝ) 1), ∀ x, (e x).1.1 = π x := by
  rw [← isIntervalProduct_empty_iff]
  constructor
  · rintro ⟨h, ⟨u, hu, hu'⟩, hπ⟩
    convert h.isIntervalProduct hu hu'
    exact (eq_empty_of_forall_notMem fun y => (not_subsingleton_iff.2 (hπ y))).symm
  · intro h
    exact ⟨h.isProduct (.inl rfl), h.exists_height, fun y => not_subsingleton_iff.1
      fun hy => h.subsingleton_iff.1 hy⟩

/-- **Products with an interval can be composed**: the composite is a product with a square. -/
theorem isProduct_comp_isProduct {Y : Manifold k} {E : Manifold (k + 1)} {E' : Manifold (k + 2)}
    {π : E → Y} {π' : E' → E}
    (h : ∃ e : PLHomeo E.carrier (Y.carrier ×ˢ Icc (0 : ℝ) 1), ∀ x, (e x).1.1 = π x)
    (h' : ∃ e : PLHomeo E'.carrier (E.carrier ×ˢ Icc (0 : ℝ) 1), ∀ x, (e x).1.1 = π' x) :
    IsProduct (π ∘ π') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  let I := Icc (0 : ℝ) 1
  let u : PLHomeo (E.carrier ×ˢ I) ((Y.carrier ×ˢ I) ×ˢ I) :=
    { toFun := fun x => ⟨((e ⟨x.1.1, x.2.1⟩).1, x.1.2), (e _).2, x.2.2⟩
      invFun := fun x => ⟨((e.symm ⟨x.1.1, x.2.1⟩).1, x.1.2), (e.symm _).2, x.2.2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := ((e.isPL.comp isPL_prod_fst).prodMk isPL_prod_snd).continuous
      continuous_invFun := ((e.symm.isPL.comp isPL_prod_fst).prodMk isPL_prod_snd).continuous
      isPL_toFun := (e.isPL.comp isPL_prod_fst).prodMk isPL_prod_snd
      isPL_invFun := (e.symm.isPL.comp isPL_prod_fst).prodMk isPL_prod_snd }
  have h1 : IsPiecewiseAffine fun x : ((Fin Y.ambientDim → ℝ) × ℝ) × ℝ => x.1.2 := .comp .snd .fst
  let v : PLHomeo ((Y.carrier ×ˢ I) ×ˢ I) (Y.carrier ×ˢ cube 2) :=
    .ofPiecewiseAffine (f := fun x => (x.1.1, ![x.1.2, x.2])) (g := fun x => ((x.1, x.2 0), x.2 1))
      ((IsPiecewiseAffine.comp .fst .fst).prodMk
        (.pi (Fin.forall_fin_two.2 ⟨h1, .snd⟩)))
      ((IsPiecewiseAffine.fst.prodMk (.apply .snd 0)).prodMk (.apply .snd 1))
      (fun x hx => ⟨hx.1.1, Fin.forall_fin_two.2 ⟨hx.1.2.1, hx.2.1⟩,
        Fin.forall_fin_two.2 ⟨hx.1.2.2, hx.2.2⟩⟩)
      (fun x hx => ⟨⟨hx.1, hx.2.1 0, hx.2.2 0⟩, hx.2.1 1, hx.2.2 1⟩) (fun _ _ => rfl)
      fun x _ => Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  refine isProduct_prod (m := 2) two_pos ((e'.trans u).trans v) fun x => (he _).trans ?_
  exact congrArg (fun x => (π x).1) (Subtype.ext (he' x))

/-- **A pinched product with an interval is determined by the set over which it is pinched**, if it
embeds in `Y × ℝ`. -/
theorem exists_homeo_of_isProduct {Y : Manifold k} {E E' : Manifold (k + 1)} {π : E → Y}
    {π' : E' → Y} (h : IsProduct π) (h' : IsProduct π')
    (hu : ∃ u : E → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) u ∧ ∀ y, InjOn u (π ⁻¹' {y}))
    (hu' : ∃ u : E' → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) u ∧ ∀ y, InjOn u (π' ⁻¹' {y}))
    (hπ : ∀ y, (π ⁻¹' {y}).Subsingleton ↔ (π' ⁻¹' {y}).Subsingleton) :
    ∃ e : E.Homeo E', ∀ x, π' (e x) = π x := by
  obtain ⟨u, hu, hui⟩ := hu
  obtain ⟨u', hu', hui'⟩ := hu'
  obtain ⟨ψ, hψ, hP, hP', e', he'⟩ := h'.isIntervalProduct hu' hui'
  obtain ⟨e, he⟩ := (h.isIntervalProduct hu hui).exists_plHomeo hψ (fun y hy => hP y ((hπ y).1 hy))
    fun y hy => hP' y fun h => hy ((hπ y).2 h)
  refine ⟨e.trans e'.symm, fun x => Subtype.ext ((he' _).symm.trans (Eq.trans ?_ (he x)))⟩
  exact congrArg (fun p => p.1.1) (e'.apply_symm_apply (e x))

/-- Over a simplex **the pinched products that are pinched over a face are the degeneracy maps**. -/
theorem isProduct_face_iff {E : Manifold (k + 1)} {π : E → simplex k} {i : Fin (k + 1)} :
    (IsProduct π ∧ ∀ y : simplex k, (π ⁻¹' {y}).Subsingleton ↔ y.1 i = 0) ↔
      ∃ e : E.Homeo (simplex (k + 1)), ∀ x, stdSimplex.map i.predAbove (e x) = π x := by
  have hu {E : Manifold (k + 1)} {π : E → simplex k} (h : IsProduct π) :
      ∃ u : E → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) u ∧ ∀ y, InjOn u (π ⁻¹' {y}) := by
    obtain ⟨u, hu, hu'⟩ := exists_injOn_of_isBall (Polytope.isBall _) h
    have h1 : k + 1 - k = 1 := Nat.add_sub_cancel_left ..
    refine ⟨fun x => u x ⟨0, h1.symm ▸ one_pos⟩, ?_, fun y x hx z hz hxz => hu' y hx hz ?_⟩
    · exact IsPL.comp (g := fun v : (univ : Set (Fin (k + 1 - k) → ℝ)) =>
        (⟨v.1 ⟨0, h1.symm ▸ one_pos⟩, trivial⟩ : (univ : Set ℝ))) (isPL_of_affine
          (((continuous_apply _).comp continuous_subtype_val).subtype_mk _) (AffineMap.proj _)
          fun _ => rfl) (f := fun x => ⟨u x, trivial⟩) hu
    · refine funext fun r => ?_
      rwa [show r = ⟨0, h1.symm ▸ one_pos⟩ from Fin.ext (by omega)]
  obtain ⟨hi, hi'⟩ := isProduct_degeneracy i
  constructor
  · rintro ⟨h, h'⟩
    exact exists_homeo_of_isProduct h hi (hu h) (hu hi) fun y => (h' y).trans (hi' y).symm
  · rintro ⟨e, he⟩
    obtain rfl : stdSimplex.map i.predAbove ∘ e = π := funext he
    have key {x y} (hx : stdSimplex.map i.predAbove x = y) :
        stdSimplex.map i.predAbove (e (e.symm x)) = y :=
      (congrArg (stdSimplex.map _) (e.apply_symm_apply x)).trans hx
    exact ⟨isProduct_comp hi e, fun y => Iff.trans
      ⟨fun h x hx z hz => EquivLike.injective e.symm (h (key hx) (key hz)),
        fun h x hx z hz => EquivLike.injective e (h hx hz)⟩ (hi' y)⟩

/-- The interval is the product of a point with an interval. -/
theorem isIntervalProduct_interval :
    IsIntervalProduct point.rim (fun _ => point.mk : interval → point) := by
  refine isIntervalProduct_empty_iff.2 ⟨.ofAffine
    ((AffineMap.const ℝ _ 0).prod (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap)
    (AffineMap.pi fun _ => AffineMap.snd) (AffineMap.continuous_of_finiteDimensional _)
    (AffineMap.continuous_of_finiteDimensional _) (fun x hx => ⟨⟨le_rfl, fun _ => zero_le_one⟩,
      hx.1 0, hx.2 0⟩) (fun p hp => ⟨fun _ => hp.2.1, fun _ => hp.2.2⟩) (fun x _ => ?_)
    (fun p _ => ?_), fun _ => rfl⟩
  · exact funext fun i => congrArg x (Subsingleton.elim (α := Fin 1) _ _)
  · exact Prod.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _) rfl

theorem isIntervalProduct_squareProj : IsIntervalProduct interval.rim square.proj := by
  have hc : IsPiecewiseAffine fun t : Fin 1 → ℝ => t 0 := IsPiecewiseAffine.id.apply 0
  have hφ (b : Bool) := (square.isPiecewiseAffine_height b).comp hc
  refine ⟨
    fun t => square.height true (interval.coord t) - square.height false (interval.coord t),
    isPL_of_isPiecewiseAffine (Q := univ) ((hφ true).sub (hφ false)) fun _ _ => trivial,
    fun t ht => ?_, fun t ht => ?_,
    .ofPiecewiseAffine
      (f := fun x => (fun _ => square.level x, x 1 - square.height false (square.level x)))
      (g := fun p => square.point (p.1 0) (p.2 + square.height false (p.1 0)))
      ((IsPiecewiseAffine.pi fun _ => square.isPiecewiseAffine_level).prodMk
        ((IsPiecewiseAffine.id.apply 1).sub
          ((square.isPiecewiseAffine_height false).comp square.isPiecewiseAffine_level)))
      (square.isPiecewiseAffine_point (hc.comp .fst)
        (IsPiecewiseAffine.snd.add ((hφ false).comp .fst)))
      (fun x hx => ⟨(square.proj ⟨x, hx⟩).2, sub_nonneg.2 (square.apply_mem ⟨x, hx⟩).1,
        sub_le_sub_right (square.apply_mem ⟨x, hx⟩).2 _⟩)
      (fun p ⟨_, h0, h1⟩ => square.point_mem.2 ⟨le_add_of_nonneg_left h0, le_sub_iff_add_le.1 h1⟩)
      (fun x _ => ?_) (fun p _ => ?_), fun _ => rfl⟩
  · show square.height true (interval.coord t) - square.height false (interval.coord t) = 0
    rcases (interval.mem_range_incl_iff t).1 ht with h | h <;> rw [h] <;> norm_num [square.height]
  · have h := mt (interval.mem_range_incl_iff t).2 ht
    rw [not_or] at h
    have h0 := (interval.coord_mem t).1.lt_of_ne' h.1
    have h1 := (interval.coord_mem t).2.lt_of_ne h.2
    exact sub_pos.2 (max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) one_pos))
  · show square.point (square.level x) (x 1 - square.height false _ + square.height false _) = x
    rw [sub_add_cancel, square.point_level]
  · refine Prod.ext (funext (Fin.forall_fin_one.2 (square.level_point _ _))) ?_
    show p.2 + square.height false (p.1 0) - square.height false (square.level _) = p.2
    rw [square.level_point, add_sub_cancel_right]

/-- **The square is a pinched product** over an interval: the fibres are its intersections with the
lines `x + y = 2 t`, which are points for `t = 0` and for `t = 1`. -/
theorem isProduct_squareProj : IsProduct square.proj ∧
    ∀ t, (square.proj ⁻¹' {t}).Subsingleton ↔ interval.coord t = 0 ∨ interval.coord t = 1 :=
  ⟨isIntervalProduct_squareProj.isProduct (.inr rfl), fun t =>
    isIntervalProduct_squareProj.subsingleton_iff.trans (interval.mem_range_incl_iff t)⟩

/-! ### Isotopies and collars -/

/-- Isotopies to the identity can be composed. -/
theorem isIsotopicToId_trans {M : Manifold k} {e e' : M.Homeo M} (h : IsIsotopicToId e)
    (h' : IsIsotopicToId e') : IsIsotopicToId (e.trans e') :=
  h.trans h'

/-- In dimension `0` only the identity is isotopic to the identity. -/
theorem isIsotopicToId_zero_iff {M : Manifold 0} {e : M.Homeo M} :
    IsIsotopicToId e ↔ ∀ x, e x = x := by
  constructor
  · rintro ⟨H, hH, h0, h1, -⟩ x
    have := (PLManifoldSanity.isTopologicalManifold M).discreteTopology
    have hc : Continuous fun t : Icc (0 : ℝ) 1 => H t x :=
      hH.continuous.comp (f := fun t : Icc (0 : ℝ) 1 =>
        (⟨(x.1, t.1), x.2, t.2⟩ : (M.carrier ×ˢ Icc (0 : ℝ) 1 : Set _)))
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
    rw [← h1]
    exact (PreconnectedSpace.constant inferInstance hc (x := 1) (y := 0)).trans (h0 x)
  · intro h
    rw [show e = .refl _ from PLHomeo.ext h]
    exact isIsotopicToId_refl M

/-- **An isotopy can move points**: the middle of the interval. -/
theorem exists_isIsotopicToId_apply_ne : ∃ e : interval.Homeo interval,
    IsIsotopicToId e ∧ ∃ x, e x ≠ x := by
  let x : interval := interval.mk 2⁻¹ ⟨by norm_num, by norm_num⟩
  have hx : x ∉ range interval.incl := fun h => by
    have h : (2⁻¹ : ℝ) = 0 ∨ (2⁻¹ : ℝ) = 1 := (interval.mem_range_incl_iff x).1 h
    norm_num at h
  have : ConnectedSpace interval := Subtype.connectedSpace
    ((convex_Icc _ _).isConnected ⟨_, x.2⟩)
  have : Nontrivial interval := ⟨x, interval.mk 0 ⟨le_rfl, zero_le_one⟩, fun h => by
    have h : (2⁻¹ : ℝ) = 0 := congrArg interval.coord h
    norm_num at h⟩
  obtain ⟨e, he, -, h⟩ := exists_isIsotopicToId_avoid (dense_compl_singleton x)
    (finite_singleton x) (disjoint_singleton_left.2 hx) one_pos
  exact ⟨e, he, x, h x rfl⟩

/-- A homeomorphism that is isotopic to the identity relative to the boundary fixes the boundary. -/
theorem apply_incl_of_isIsotopicToId {M : Manifold (k + 1)} {e : M.Homeo M} (h : IsIsotopicToId e)
    (x : M.boundary) : e (M.incl x) = M.incl x :=
  h.apply_of_mem_rim ⟨x, rfl⟩

/-- **Alexander's trick**: a homeomorphism of a ball is isotopic to the identity relative to the
boundary if and only if it fixes the boundary. -/
theorem isIsotopicToId_iff {B : Manifold (k + 1)} (hB : B.IsBall) {e : B.Homeo B} :
    IsIsotopicToId e ↔ ∀ x, e (B.incl x) = B.incl x :=
  ⟨apply_incl_of_isIsotopicToId, fun h =>
    FurtherNotions.AlexanderTrick.isIsotopicToId hB fun _ ⟨x, hx⟩ => hx ▸ h x⟩

/-- **Collaring homeomorphisms of the interval with small support**: a collar is attached at the
right end, the last piece of length `ε` is squeezed to its left half, and the collar becomes the
right half. -/
theorem exists_collaringHomeo_min {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : CollaringHomeo interval, (∀ x, interval.coord (C.glue.proj (C.inl x)) =
      min (interval.coord x) ((interval.coord x + 1 - ε) / 2)) ∧
      (∀ y, interval.coord (interval.incl (C.base y)) = 1) ∧
        ∀ e, 1 - ε / 2 ≤ interval.coord (C.glue.proj (C.inr e)) := by
  obtain ⟨p, hp⟩ := (interval.mem_range_incl_iff (interval.mk 1 (by norm_num))).2 (Or.inr rfl)
  obtain ⟨q, hq⟩ := (interval.mem_range_incl_iff (interval.mk 0 (by norm_num))).2 (Or.inl rfl)
  have hp1 : interval.coord (interval.incl p) = 1 := congrArg interval.coord hp
  have hq0 : interval.coord (interval.incl q) = 0 := congrArg interval.coord hq
  let a (x : interval) : interval := interval.mk (min (interval.coord x)
    ((interval.coord x + 1 - ε) / 2)) ⟨le_min (interval.coord_mem x).1
      (by linarith [(interval.coord_mem x).1]), (min_le_left _ _).trans (interval.coord_mem x).2⟩
  have ha (x) : interval.coord (a x) =
    min (interval.coord x) ((interval.coord x + 1 - ε) / 2) := rfl
  let b := interval.affine (ε / 2) (1 - ε / 2) ⟨by linarith, by linarith⟩ (by norm_num)
  have hb (x) : interval.coord (b x) = ε / 2 * interval.coord x + (1 - ε / 2) := rfl
  have hab : PLTopology.IsCover a b (fun _ : point => p) fun _ => q := by
    have hx (x : interval) := interval.coord_mem x
    have h0 := (IsPiecewiseAffine.id (E := Fin 1 → ℝ)).apply 0
    refine ⟨isPL_of_isPiecewiseAffine (IsPiecewiseAffine.pi fun _ : Fin 1 =>
      h0.min (((h0.add (.const 1)).sub (.const ε)).mul_const 2⁻¹)) fun x hx => (a ⟨x, hx⟩).2,
      interval.isPL_affine _ _, fun x y h => interval.ext ?_,
      interval.affine_injective _ _ (by positivity), fun x => ?_, isPL_const_point p,
      isPL_const_point q, fun _ _ _ => point.eq _ _, fun _ _ _ => point.eq _ _, fun x y => ?_⟩
    · have h : min _ _ = min _ _ := congrArg interval.coord h
      rcases lt_trichotomy (interval.coord x) (interval.coord y) with h' | h' | h'
      · exact (h.not_lt (min_lt_min h' (by linarith))).elim
      · exact h'
      · exact (h.not_gt (min_lt_min h' (by linarith))).elim
    · obtain ⟨h0, h1⟩ := hx x
      rcases le_total (interval.coord x) (1 - ε / 2) with h | h
      · refine .inl ⟨interval.mk (max (interval.coord x) (2 * interval.coord x - 1 + ε))
          ⟨h0.trans (le_max_left _ _), max_le h1 (by linarith)⟩, interval.ext ?_⟩
        show min (max _ _) ((max _ _ + 1 - ε) / 2) = _
        rcases le_total (interval.coord x) (2 * interval.coord x - 1 + ε) with h' | h'
        · rw [max_eq_right h', min_eq_right (by linarith)]
          ring
        · rw [max_eq_left h', min_eq_left (by linarith)]
      · refine .inr ⟨interval.mk ((interval.coord x - (1 - ε / 2)) / (ε / 2))
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩,
          interval.ext ?_⟩
        show ε / 2 * ((interval.coord x - (1 - ε / 2)) / (ε / 2)) + (1 - ε / 2) = _
        rw [mul_div_cancel₀ _ (half_pos hε).ne', sub_add_cancel]
    · constructor
      · intro h
        have h1 : interval.coord (a x) = ε / 2 * interval.coord y + (1 - ε / 2) :=
          congrArg interval.coord h
        have h2 : interval.coord (a x) ≤ (interval.coord x + 1 - ε) / 2 := min_le_right _ _
        have h3 := mul_nonneg (half_pos hε).le (hx y).1
        have h4 : ε / 2 * interval.coord y = 0 := by linarith [(hx x).2]
        exact ⟨point.mk, interval.ext (hp1 ▸ by linarith [(hx x).2]), interval.ext
          (hq0 ▸ (mul_eq_zero.1 h4).resolve_left (by positivity))⟩
      · rintro ⟨-, rfl, rfl⟩
        refine interval.ext ?_
        rw [ha, hb, hp1, hq0, min_eq_right (by linarith)]
        ring
  obtain ⟨Z, i, j, hij⟩ := PLTopology.exists_isSum interval interval
  have hi (x) : interval.coord ((PLTopology.gluingOfCover hij hab).proj (i x)) = _ :=
    (congrArg interval.coord (PLTopology.gluingOfCover_proj_left hij hab x)).trans (ha x)
  have hj (x) : interval.coord ((PLTopology.gluingOfCover hij hab).proj (j x)) = _ :=
    (congrArg interval.coord (PLTopology.gluingOfCover_proj_right hij hab x)).trans (hb x)
  have hj' (x) : 1 - ε / 2 ≤ interval.coord ((PLTopology.gluingOfCover hij hab).proj (j x)) := by
    rw [hj]
    exact le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (interval.coord_mem x).1)
  let r := interval.affine ε (1 - ε) ⟨by linarith, by linarith⟩ (by norm_num)
  have hr {x} (h : 1 - ε ≤ interval.coord x) : ∃ c, x = r c := by
    refine ⟨interval.mk ((interval.coord x - (1 - ε)) / ε) ⟨div_nonneg (by linarith) hε.le,
      (div_le_one hε).2 (by linarith [(interval.coord_mem x).2])⟩, interval.ext ?_⟩
    show _ = ε * ((interval.coord x - (1 - ε)) / ε) + (1 - ε)
    rw [mul_div_cancel₀ _ hε.ne', sub_add_cancel]
  refine ⟨{
    collar := interval
    sum := Z
    inl := i
    inr := j
    isSum := hij
    glue := PLTopology.gluingOfCover hij hab
    base := fun _ => p
    inl_base := fun _ => rfl
    proj := _
    isProduct_proj := isIntervalProduct_interval.isProduct (.inr rfl)
    exists_height := isIntervalProduct_interval.exists_height
    subsingleton_proj := fun _ h => h.elim
    exists_inr_eq := fun _ => ⟨interval.incl q, rfl, point.eq _ _⟩
    inner := interval
    innerIncl := r
    isPL_innerIncl := interval.isPL_affine _ _
    innerIncl_injective := interval.affine_injective _ _ hε.ne'
    innerProj := _
    isProduct_innerProj := isIntervalProduct_interval.isProduct (.inr rfl)
    exists_innerHeight := isIntervalProduct_interval.exists_height
    subsingleton_innerProj := fun _ h => h.elim
    exists_innerIncl_eq := fun _ =>
      (hr (by rw [hp1]; linarith)).imp fun _ h => ⟨h.symm, point.eq _ _⟩
    glue_boundary := fun b hb => interval.ext ?_
    glue_outside := fun m hm => interval.ext ((hi m).trans (min_eq_left ?_))
    glue_inner := fun c => (hr ?_).imp fun _ h => ⟨h, point.eq _ _⟩
    glue_collar := fun e => (hr ((hj' e).trans' (by linarith))).imp fun _ h => ⟨h, point.eq _ _⟩ },
    hi, fun _ => hp1, hj'⟩
  · rcases (interval.mem_range_incl_iff _).1 (mem_range_self b) with h | h
    · refine (hi _).trans ?_
      rw [h, min_eq_left (by linarith)]
    · exact (hb ⟨point.mk, interval.incl_injective (interval.ext (hp1.trans h.symm))⟩).elim
  · by_contra! h
    exact hm ((hr (by linarith)).imp fun _ h => h.symm)
  · have h : 1 - ε ≤ interval.coord (r c) :=
      le_add_of_nonneg_left (mul_nonneg hε.le (interval.coord_mem c).1)
    exact (hi _).ge.trans' (le_min h (by linarith))

/-- **A collaring homeomorphism of the interval**: a collar is attached at the right end, the
interval is squeezed to its left half, and the collar becomes the right half. -/
theorem exists_collaringHomeo : ∃ C : CollaringHomeo interval,
    (∀ x, interval.coord (C.glue.proj (C.inl x)) = 2⁻¹ * interval.coord x) ∧
      (∀ y, interval.coord (interval.incl (C.base y)) = 1) ∧
        ∀ e, 2⁻¹ ≤ interval.coord (C.glue.proj (C.inr e)) := by
  obtain ⟨C, h, hb, hr⟩ := exists_collaringHomeo_min one_pos le_rfl
  refine ⟨C, fun x => (h x).trans ?_, hb, fun e => (hr e).trans' (by norm_num)⟩
  rw [add_sub_cancel_right, min_eq_right (half_le_self (interval.coord_mem x).1), div_eq_inv_mul]

/-- **A pinched collar**: it is attached along the lower and the right side of the square, and the
square is squeezed to its upper half. -/
theorem exists_collaringHomeo_square :
    ∃ C : CollaringHomeo square, C.glue.seam.rim.Nonempty := by
  obtain ⟨Z, i, j, hij⟩ := PLTopology.exists_isSum square square
  have hi := PLTopology.gluingOfCover_proj_left hij square.isCover_half
  have hj := PLTopology.gluingOfCover_proj_right hij square.isCover_half
  refine ⟨{
    collar := square
    sum := Z
    inl := i
    inr := j
    isSum := hij
    glue := PLTopology.gluingOfCover hij square.isCover_half
    base := square.side false
    inl_base := fun _ => rfl
    proj := square.proj
    isProduct_proj := isProduct_squareProj.1
    exists_height := isIntervalProduct_squareProj.exists_height
    subsingleton_proj := fun _ => isIntervalProduct_squareProj.subsingleton_iff.2
    exists_inr_eq := fun t => ⟨square.incl (square.side true t), rfl, square.proj_side _ _⟩
    inner := square
    innerIncl := id
    isPL_innerIncl := isPL_id
    innerIncl_injective := injective_id
    innerProj := square.proj
    isProduct_innerProj := isProduct_squareProj.1
    exists_innerHeight := isIntervalProduct_squareProj.exists_height
    subsingleton_innerProj := fun _ => isIntervalProduct_squareProj.subsingleton_iff.2
    exists_innerIncl_eq := fun t => ⟨_, rfl, square.proj_side _ t⟩
    glue_boundary := fun b hb => (hi _).trans ?_
    glue_outside := fun m hm => (hm ⟨m, rfl⟩).elim
    glue_inner := fun x => ⟨_, rfl, (congrArg square.proj (hi x)).trans (square.proj_half _ x)⟩
    glue_collar := fun x => ⟨_, rfl, (congrArg square.proj (hj x)).trans (square.proj_half _ x)⟩ },
    interval.mk 0 ⟨le_rfl, zero_le_one⟩, (interval.mem_range_incl_iff _).2 (Or.inl rfl)⟩
  obtain ⟨_ | _, h⟩ := (square.mem_range_incl_iff _).1 (mem_range_self b)
  exacts [(hb ⟨_, square.incl_injective (square.eq_side h).symm⟩).elim, square.half_true_incl h]

/-- **The collar can be collapsed**: the homeomorphism `M ∪ (Y × I) → M` has a left inverse on `M`
that is homotopic to the identity relative to the boundary. -/
theorem exists_collapse_homotopicRel {M : Manifold (k + 1)} (C : CollaringHomeo M) :
    ∃ ρ : C(M, M), (∀ m, ρ (C.glue.proj (C.inl m)) = m) ∧
      ρ.HomotopicRel (.id M) (range M.incl) :=
  let ⟨ρ, h, _, h'⟩ := C.exists_retraction
  ⟨ρ, h, h'⟩

/-- **The intervals of a collaring homeomorphism**: the fibre of the collar over a point of `Y` is
taken to an arc in `M` that ends at this point.  Over the boundary of `Y` the arc is a point. -/
theorem exists_path {M : Manifold (k + 1)} (C : CollaringHomeo M) (y : C.glue.seam) :
    ∃ γ : Path (C.glue.proj (C.inl (M.incl (C.base y)))) (M.incl (C.base y)),
      range γ = (fun e => C.glue.proj (C.inr e)) '' (C.proj ⁻¹' {y}) ∧
        (Injective γ ↔ y ∉ C.glue.seam.rim) :=
  C.exists_path y

/-- **The bicollar is pinched over the boundary of `Y`**, and nowhere else. -/
theorem image_fibre_eq_singleton_iff {M : Manifold (k + 1)} (C : CollaringHomeo M)
    {y : C.glue.seam} :
    C.innerIncl '' (C.innerProj ⁻¹' {y}) = {M.incl (C.base y)} ↔ y ∈ C.glue.seam.rim := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ C.isIntervalProduct_innerProj.subsingleton_iff
  · exact subsingleton_of_image C.innerIncl_injective _ (h ▸ subsingleton_singleton)
  · obtain ⟨c, hc, hy⟩ := C.exists_innerIncl_eq y
    rw [h.eq_singleton_of_mem hy, image_singleton, hc]

/-- **The boundary points that move** are the inner points of `Y`. -/
theorem proj_inl_incl_eq_iff {M : Manifold (k + 1)} (C : CollaringHomeo M) {b : M.boundary} :
    C.glue.proj (C.inl (M.incl b)) = M.incl b ↔ b ∉ C.base '' C.glue.seam.rimᶜ :=
  C.proj_inl_incl_eq_iff

/-- **The points that move** lie on the fibres of the bicollar over the inner points of `Y`. -/
theorem exists_of_proj_inl_ne {M : Manifold (k + 1)} (C : CollaringHomeo M) {m : M}
    (hm : C.glue.proj (C.inl m) ≠ m) : ∃ c, C.innerIncl c = m ∧ C.innerProj c ∉ C.glue.seam.rim :=
  C.exists_of_proj_inl_ne hm

/-- **No two points are exchanged** by a collaring homeomorphism. -/
theorem apply_eq_of_apply_apply_eq {M : Manifold (k + 1)} (C : CollaringHomeo M) {m : M}
    (hm : C.glue.proj (C.inl (C.glue.proj (C.inl m))) = m) : C.glue.proj (C.inl m) = m :=
  FurtherNotions.CollarFibres.apply_eq_of_apply_apply_eq C hm

/-- **The fibres of a bicollar have to be preserved**: a collaring homeomorphism of the square,
followed by a certain homeomorphism that fixes the boundary, is not a collaring homeomorphism, for
any choice of collars. -/
theorem exists_forall_exists_ne (C : CollaringHomeo square) :
    ∃ e : square.Homeo square, (∀ b, e (square.incl b) = square.incl b) ∧
      ∀ C' : CollaringHomeo square, ∃ m, C'.glue.proj (C'.inl m) ≠ e (C.glue.proj (C.inl m)) :=
  FurtherNotions.CollarFibres.exists_forall_exists_ne C

/-! ### Maps to a space -/

/-- **Maps to a space**: a field on `X` is a continuous map from `X` to `T`, and it splits along
everything. -/
def maps (n : ℕ) (T : Type) [TopologicalSpace T] : SystemOfFields n where
  Field {k} X := {_x : C(X, T) // k ≤ n}
  Restricts f x z := ⇑z.1 = x.1 ∘ f
  isEmpty_field X h := ⟨fun x => h.not_ge x.2⟩
  nonempty_field X h hX := ⟨⟨⟨fun x => hX.elim x, continuous_of_const fun x => hX.elim x⟩, h⟩⟩
  restricts_id x := rfl
  restricts_unique h h' := Subtype.ext (DFunLike.coe_injective (h.trans h'.symm))
  restricts_comp {_ _ _ _ _ _ f g x z w} (h : ⇑z.1 = x.1 ∘ f) (h' : ⇑w.1 = z.1 ∘ g) :=
    show ⇑w.1 = (x.1 ∘ f) ∘ g by rw [h', h]
  restricts_of_comp {_ _ _ _ _ _ f g x z w} _ (h : ⇑z.1 = x.1 ∘ f) (h' : ⇑w.1 = x.1 ∘ (f ∘ g)) :=
    show ⇑w.1 = z.1 ∘ g by rw [h', h]; rfl
  restricts_of_range_eq _ h hx hx' hz :=
    hz.trans (eqOn_range.1 ((eqOn_range.2 (hx.symm.trans hx')).mono h.subset))
  exists_restricts_homeo e x := ⟨⟨x.1.comp ⟨e, map_continuous e⟩, x.2⟩, rfl⟩
  exists_restricts_boundary {k X} x :=
    ⟨⟨x.1.comp ⟨X.incl, X.isPL_incl.continuous⟩, (Nat.le_succ _).trans x.2⟩, rfl⟩
  exists_restricts_summand h z := ⟨⟨z.1.comp ⟨_, h.isPL_left.continuous⟩, z.2⟩, rfl⟩
  exists_sum h x y := by
    obtain ⟨z, hx, hy⟩ := h.exists_continuousMap x.1 y.1
    exact ⟨⟨z, x.2⟩, funext fun p => (hx p).symm, funext fun p => (hy p).symm⟩
  restricts_sum {_ _ _ _ _ _ i j f w x y z} h (hx : ⇑x.1 = z.1 ∘ i) (hy : ⇑y.1 = z.1 ∘ j)
      (hfx : ⇑x.1 = w.1 ∘ (f ∘ i)) (hfy : ⇑y.1 = w.1 ∘ (f ∘ j)) := by
    refine funext fun p => ?_
    rcases PLTopology.IsSum.exists_left_or_right h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact congrFun (hx.symm.trans hfx) q
    · exact congrFun (hy.symm.trans hfy) q
  existsUnique_glue g x y (hx : ⇑y.1 = x.1 ∘ (_ ∘ g.fst)) (hy : ⇑y.1 = x.1 ∘ (_ ∘ g.snd)) := by
    obtain ⟨w, hw⟩ := g.exists_continuousMap x.1 fun p => congrFun (hx.symm.trans hy) p
    exact ⟨⟨w, x.2⟩, funext fun p => (hw p).symm, fun w' (h : ⇑x.1 = w'.1 ∘ g.proj) =>
      Subtype.ext (DFunLike.coe_injective (g.proj_surjective.injective_comp_right
        (h.symm.trans (funext fun p => (hw p).symm))))⟩
  exists_restricts_seam g w x h := ⟨⟨x.1.comp ⟨_, (Manifold.isPL_incl _).continuous.comp
    g.isPL_fst.continuous⟩, (Nat.le_succ _).trans x.2⟩, rfl⟩
  restricts_glue g _ _ _ _ hw hv := g.proj_surjective.injective_comp_right (hw.symm.trans hv)
  restricts_boundary_glue {k X W} g {w w' x x' b c} (hw : ⇑x.1 = _) (hw' : ⇑x'.1 = _)
      (hb : ⇑b.1 = _) (hb' : ⇑b.1 = _) hc := by
    rw [hw] at hb
    rw [hw'] at hb'
    exact hc.trans (eqOn_range.1 ((eqOn_range (f := g.proj ∘ X.incl).2
      (hb.symm.trans hb')).mono g.range_incl_subset))
  exists_productField hk h _ _ _ y := ⟨⟨y.1.comp ⟨_, h.continuous⟩, hk⟩, rfl⟩
  exists_splitting_near g w ε hε := ⟨.refl _, ⟨w.1.comp ⟨_, g.isPL_proj.continuous⟩, w.2⟩,
    fun p => (dist_self p).trans_lt hε, rfl⟩
  exists_isMeagre_restricts_sublevel h _ x :=
    ⟨∅, .empty, fun t _ L i hi _ _ => ⟨⟨x.1.comp ⟨i, hi.continuous⟩, x.2⟩, rfl⟩⟩
  exists_eqvGen_glue g w R r _ _ _ _ :=
    ⟨w, ⟨w.1.comp ⟨_, g.isPL_proj.continuous⟩, w.2⟩, rfl, Relation.EqvGen.refl _⟩

/-- There are systems of fields in every dimension. -/
theorem nonempty_systemOfFields (n : ℕ) : Nonempty (SystemOfFields n) := ⟨maps n ℝ⟩

/-- Restriction of maps is composition. -/
theorem restricts_maps_iff {T : Type} [TopologicalSpace T] {l : ℕ} {Z : Manifold l}
    {X : Manifold k} {f : Z → X} {x : (maps n T).Field X} {z : (maps n T).Field Z} :
    (maps n T).Restricts f x z ↔ ∀ p, z.1 p = x.1 (f p) :=
  funext_iff

/-- **Collar images of maps**: the map `x'` is `x` on the copy of `M`, and on the collar it is
constant along the fibres. -/
theorem isCollarImage_maps_iff {T : Type} [TopologicalSpace T] {M : Manifold (k + 1)}
    {x x' : (maps n T).Field M} : IsCollarImage (maps n T) x x' ↔ ∃ C : CollaringHomeo M,
      (∀ m, x'.1 (C.glue.proj (C.inl m)) = x.1 m) ∧
        ∀ e, x'.1 (C.glue.proj (C.inr e)) = x.1 (M.incl (C.base (C.proj e))) := by
  constructor
  · rintro ⟨C, y, z, hy, hz, hl, hr⟩
    exact ⟨C, fun m => (congrFun hl m).symm, fun e =>
      (congrFun hr e).symm.trans ((congrFun hz e).trans (congrFun hy _))⟩
  · rintro ⟨C, hl, hr⟩
    have hi := M.isPL_incl.continuous.comp C.continuous_base
    exact ⟨C, ⟨x.1.comp ⟨_, hi⟩, (Nat.le_succ _).trans x.2⟩,
      ⟨x.1.comp ⟨_, hi.comp C.isProduct_proj.continuous⟩, x.2⟩, rfl, rfl,
        funext fun m => (hl m).symm, funext fun e => (hr e).symm⟩

/-- **A collar image on the interval**: the function `t` is taken to `min (2 * t) 1`, and not the
other way round. -/
theorem isCollarImage_coord {x x' : (maps 1 ℝ).Field interval}
    (hx : ∀ p, x.1 p = interval.coord p) (hx' : ∀ p, x'.1 p = min (2 * interval.coord p) 1) :
    IsCollarImage (maps 1 ℝ) x x' ∧ ¬IsCollarImage (maps 1 ℝ) x' x := by
  constructor
  · obtain ⟨C, hl, hb, hr⟩ := exists_collaringHomeo
    refine isCollarImage_maps_iff.2 ⟨C, fun m => ?_, fun e => ?_⟩
    · rw [hx, hx', hl, mul_inv_cancel_left₀ two_ne_zero, min_eq_left (interval.coord_mem m).2]
    · rw [hx, hx', hb, min_eq_right ((inv_le_iff_one_le_mul₀' two_pos).1 (hr e))]
  · intro h
    obtain ⟨C, hl, -⟩ := isCollarImage_maps_iff.1 h
    obtain ⟨ρ, hρ, -⟩ := exists_collapse_homotopicRel C
    have h2 (m m' : interval) (h : x'.1 m = x'.1 m') : m = m' := by
      rw [← hl, ← hl, hx, hx] at h
      rw [← hρ m, ← hρ m', interval.ext h]
    have h3 := congrArg interval.coord (h2 (interval.mk 2⁻¹ ⟨by norm_num, by norm_num⟩)
      (interval.mk 1 ⟨zero_le_one, le_rfl⟩) (by
        rw [hx', hx']
        show min (2 * (2⁻¹ : ℝ)) 1 = min (2 * 1) 1
        norm_num))
    exact absurd h3 (show (2⁻¹ : ℝ) ≠ 1 by norm_num)

/-- **Extended isotopic maps are homotopic** relative to the boundary. -/
theorem homotopicRel_of_extendedIsotopic {T : Type} [TopologicalSpace T] {M : Manifold (k + 1)}
    {x x' : (maps n T).Field M} (h : ExtendedIsotopic (maps n T) x x') :
    x.1.HomotopicRel x'.1 (range M.incl) := by
  induction h with
  | rel x x' h =>
    obtain ⟨e, ⟨H, hH, hH0, hH1, hHb⟩, he⟩ | ⟨C, y, z, hy, hz, hl, hr⟩ := h
    · replace he (p : M) : x.1 p = x'.1 (e p) := congrFun he p
      have hc : Continuous fun p : unitInterval × M => H p.1 p.2 :=
        hH.continuous.comp (f := fun p : unitInterval × M =>
          (⟨(p.2, p.1), p.2.2, p.1.2⟩ : (M.carrier ×ˢ Icc (0 : ℝ) 1 : Set _)))
          ((continuous_subtype_val.comp continuous_snd).prodMk
            (continuous_subtype_val.comp continuous_fst) |>.subtype_mk _)
      have h : (ContinuousMap.id M).HomotopicRel ⟨e, map_continuous e⟩ (range M.incl) :=
        ⟨⟨⟨⟨_, hc⟩, hH0, hH1⟩, fun t p hp => hHb t p hp⟩⟩
      have h' := h.comp_continuousMap x'.1
      rw [show x'.1.comp ⟨e, map_continuous e⟩ = x.1 from ContinuousMap.ext fun p => (he p).symm]
        at h'
      exact h'.symm
    · obtain ⟨ρ, hρl, hρr, hρ⟩ := C.exists_retraction
      have h : x'.1 = x.1.comp ρ := ContinuousMap.ext fun m => by
        rcases C.proj_cases m with ⟨m', rfl⟩ | ⟨e, rfl⟩
        · exact (congrFun hl m').symm.trans (congrArg x.1 (hρl m').symm)
        · refine (congrFun hr e).symm.trans ((congrFun hz e).trans ((congrFun hy _).trans ?_))
          exact congrArg x.1 (hρr e).symm
      rw [h]
      exact (hρ.comp_continuousMap x.1).symm
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Extended isotopic maps have the same values. -/
theorem range_eq_of_extendedIsotopic {T : Type} [TopologicalSpace T] {M : Manifold (k + 1)}
    {x x' : (maps n T).Field M} (h : ExtendedIsotopic (maps n T) x x') :
    range x.1 = range x'.1 := by
  induction h with
  | rel x x' h =>
    obtain ⟨e, -, he⟩ | ⟨C, y, z, hy, hz, hl, hr⟩ := h
    · rw [show ⇑x.1 = x'.1 ∘ e from he, (EquivLike.surjective e).range_comp]
    · refine subset_antisymm ?_ ?_
      · rw [show ⇑x.1 = x'.1 ∘ _ from hl]
        exact range_comp_subset_range _ _
      · rintro _ ⟨m, rfl⟩
        rcases C.proj_cases m with ⟨m', rfl⟩ | ⟨e, rfl⟩
        · exact ⟨m', congrFun hl m'⟩
        · exact ⟨_, ((congrFun hr e).symm.trans ((congrFun hz e).trans (congrFun hy _))).symm⟩
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- **Homeomorphic fields need not be isotopic**: two circles are mapped to two points, and then
they are exchanged. -/
theorem exists_not_extendedIsotopic_map : ∃ (S : SystemOfFields 1) (M : Manifold 1) (e : M.Homeo M)
    (x : S.Field M), S.bd (S.map e x) = S.bd x ∧ ¬ExtendedIsotopic S x (S.map e x) := by
  let D := cubeManifold 2
  obtain ⟨Z, i, j, h⟩ := PLTopology.exists_isSum D D
  obtain ⟨w, hw, hwi, hwj⟩ := PLTopology.IsSum.exists_desc h h.isPL_right h.isPL_left
  have hww (z : Z) : w (w z) = z := by
    rcases PLTopology.IsSum.exists_left_or_right h z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hwi, hwj]
    · rw [hwj, hwi]
  obtain ⟨e, rfl⟩ := PLTopology.exists_homeo_of_bijective hw (Involutive.bijective hww)
  obtain ⟨x, hxi, hxj⟩ := h.exists_continuousMap (.const D true) (.const D false)
  let x' : (maps 1 Bool).Field Z.boundary :=
    ⟨x.comp ⟨Z.incl, Z.isPL_incl.continuous⟩, le_rfl⟩
  have hZ : IsEmpty Z.boundary.boundary := PLManifoldSanity.isEmpty_boundary_boundary Z
  refine ⟨maps 1 Bool, Z.boundary, e.boundary, x', ?_, fun hx => ?_⟩
  · exact Subtype.ext (ContinuousMap.ext fun p => hZ.elim p)
  · obtain ⟨H⟩ := homotopicRel_of_extendedIsotopic hx
    obtain ⟨b, -⟩ := (PLManifoldSanity.range_incl_cubeManifold (k := 1)
      ⟨0, le_rfl, fun _ => zero_le_one⟩).2 ⟨0, Or.inl rfl⟩
    let p : Z.boundary := PLTopology.IsSum.boundaryLeft h b
    have h0 : x'.1 (e.boundary p) = false := (congrArg x (hwi _)).trans (hxj _)
    have h1 : ((maps 1 Bool).map e.boundary x').1 (e.boundary p) = true :=
      (congrFun ((maps 1 Bool).restricts_map e.boundary x') p).symm.trans (hxi _)
    rw [← H.apply_zero] at h0
    rw [← H.apply_one] at h1
    have h2 := PreconnectedSpace.constant inferInstance (H.continuous.comp
      (continuous_id.prodMk (continuous_const (y := e.boundary p)))) (x := 0) (y := 1)
    exact Bool.false_ne_true (h0.symm.trans (h2.trans h1))

/-- **Isotopies change fields**, also where no collar can be attached: a circle is moved in
itself. -/
theorem exists_extendedIsotopic_ne : ∃ (S : SystemOfFields 1) (M : Manifold 1) (x x' : S.Field M),
    IsEmpty M.boundary ∧ x ≠ x' ∧ ExtendedIsotopic S x x' := by
  let M := (cubeManifold 2).boundary
  have hM : IsEmpty M.boundary := PLManifoldSanity.isEmpty_boundary_boundary _
  let g := PLManifoldSanity.closeUp
  let p : M := g.proj ((cubeManifold 1).incl PLManifoldSanity.start)
  obtain ⟨e, he, -, hp⟩ := exists_isIsotopicToId_avoid g.dense_compl_image (finite_singleton p)
    (disjoint_singleton_left.2 fun ⟨b, _⟩ => hM.elim b) one_pos
  refine ⟨maps 1 M, M, ⟨⟨e, map_continuous e⟩, le_rfl⟩, ⟨.id M, le_rfl⟩, hM, fun h => hp p rfl ?_,
    .rel _ _ (.inl ⟨e, he, rfl⟩)⟩
  rw [show e p = p from congr($(h).1 p)]
  exact ⟨_, mem_range_self _, rfl⟩

/-- **Collar maps change fields** more than homeomorphisms do: an injective function on the interval
becomes constant near the end. -/
theorem exists_extendedIsotopic_forall_map_ne : ∃ (S : SystemOfFields 1) (M : Manifold 1)
    (x x' : S.Field M), (∀ e : M.Homeo M, S.map e x ≠ x') ∧ ExtendedIsotopic S x x' := by
  obtain ⟨C, hC, -⟩ := exists_collaringHomeo
  obtain ⟨ρ, hl, hr, ⟨H⟩⟩ := C.exists_retraction
  have hb (b : interval.boundary) : ρ (interval.incl b) = interval.incl b :=
    H.fst_eq_snd (mem_range_self b)
  let c : C(interval, ℝ) := ⟨interval.coord, interval.continuous_coord⟩
  have hi := interval.isPL_incl.continuous.comp C.continuous_base
  refine ⟨maps 1 ℝ, interval, ⟨c, le_rfl⟩, ⟨c.comp ρ, le_rfl⟩, fun e he => ?_,
    .rel _ _ (.inr ⟨C, ⟨c.comp ⟨_, hi⟩, zero_le_one⟩,
      ⟨c.comp ⟨_, hi.comp C.isProduct_proj.continuous⟩, le_rfl⟩, rfl, rfl,
        funext fun m => congrArg c (hl m).symm, funext fun e => congrArg c (hr e).symm⟩)⟩
  have hρ : Injective (c.comp ρ) := fun p q h => by
    have h0 (p) : c p = c (ρ (e p)) := congrFun ((maps 1 ℝ).restricts_homeo_iff.2 he) p
    have := (h0 (e.symm p)).trans ((congrArg (c ∘ ρ) (e.apply_symm_apply p)).trans
      (h.trans ((congrArg (c ∘ ρ) (e.apply_symm_apply q)).symm.trans (h0 (e.symm q)).symm)))
    exact EquivLike.injective e.symm (interval.ext this)
  obtain ⟨b, h1⟩ : ∃ b, interval.coord (interval.incl b) = 1 :=
    ((interval.mem_range_incl_iff (interval.mk 1 ⟨zero_le_one, le_rfl⟩)).2 (.inr rfl)).imp
      fun _ => congrArg interval.coord
  have h2 := hC (interval.incl b)
  rw [hρ (congrArg c ((hl (interval.incl b)).trans (hb b).symm)), h1] at h2
  norm_num at h2

/-! ### Labelled points -/

section Points

variable {A : Type} [One A]

/-- A field with a point on the seam of a gluing does not split. -/
theorem not_restricts_proj {X W : Manifold (k + 1)} (g : Gluing X W) {w : (points n A).Field W}
    {s : g.seam} (hs : w.1 (g.proj (X.incl (g.fst s))) ≠ 1) (x : (points n A).Field X) :
    ¬(points n A).Restricts g.proj w x := fun h =>
  hs ((congrFun h _).symm.trans (apply_incl x (mem_range_self (g.fst s))))

/-- There is a field with one labelled point, anywhere in the interior. -/
theorem exists_apply_eq {X : Manifold (k + 1)} (p : X) (hp : p ∉ range X.incl) (a : A) :
    ∃ x : (points (k + 1) A).Field X, x.1 p = a := by
  classical
  exact ⟨⟨Pi.mulSingle p a, (finite_singleton p).subset Pi.mulSupport_mulSingle_subset,
    (Set.disjoint_singleton_left.2 hp).mono_left Pi.mulSupport_mulSingle_subset, le_rfl,
    fun h => (lt_irrefl _ h).elim⟩, Pi.mulSingle_eq_same (M := fun _ => A) p a⟩

/-- There is a field with a point in the middle of the interval. -/
theorem exists_apply_ne (p : interval) (hp : interval.coord p = 2⁻¹) :
    ∃ x : (points 1 (Multiplicative ℕ)).Field interval, x.1 p ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_ne (1 : Multiplicative ℕ)
  obtain ⟨x, hx⟩ := exists_apply_eq (k := 0) p (fun h => by
    have h := (interval.mem_range_incl_iff p).1 h
    rw [hp] at h
    norm_num at h) a
  exact ⟨x, hx.trans_ne ha⟩

/-- **A field need not split along a cut**: a point in the middle of the interval. -/
theorem exists_forall_not_restricts_proj : ∃ (S : SystemOfFields 1) (X W : Manifold 1)
    (g : Gluing X W) (w : S.Field W), ∀ x, ¬S.Restricts g.proj w x := by
  obtain ⟨p, q, hp, hq, h⟩ := interval.exists_isCover_halves
  obtain ⟨Z, i, j, hij⟩ := PLTopology.exists_isSum interval interval
  let g := PLTopology.gluingOfCover hij h
  obtain ⟨w, hw⟩ := exists_apply_ne (g.proj (i (interval.incl p))) <| by
    rw [PLTopology.gluingOfCover_proj_left, interval.coord_lowerHalf, hp, mul_one]
  exact ⟨_, Z, interval, g, w, not_restricts_proj g (s := point.mk) hw⟩

/-- **A field need not restrict to a sublevel set**: the same point, and the lower half. -/
theorem exists_forall_not_restricts_lowerHalf :
    ∃ (S : SystemOfFields 1) (x : S.Field interval), ∀ y, ¬S.Restricts interval.lowerHalf x y := by
  obtain ⟨p, q, hp, -⟩ := interval.exists_isCover_halves
  obtain ⟨x, hx⟩ := exists_apply_ne (interval.lowerHalf (interval.incl p)) <| by
    rw [interval.coord_lowerHalf, hp, mul_one]
  exact ⟨_, x, fun y h => hx ((congrFun h _).symm.trans (apply_incl y (mem_range_self p)))⟩

/-- Points with different labels are not isotopic. -/
theorem exists_not_extendedIsotopic {A : Type} [CommMonoid A] {B : Manifold (n + 1)} (hB : B.IsBall)
    {a b : A} (hab : a ≠ b) : ∃ x y : (points (n + 1) A).Field B, labelProd x = a ∧
      labelProd y = b ∧ ¬ExtendedIsotopic (points (n + 1) A) x y := by
  obtain ⟨x, rfl⟩ := exists_labelProd_eq hB a
  obtain ⟨y, rfl⟩ := exists_labelProd_eq hB b
  exact ⟨x, y, rfl, rfl, fun h => hab h.labelProd_congr⟩

end Points

/-! ### Levels -/

/-- The part of the interval below a level ends at this level. -/
theorem exists_range_eq_sublevel {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ i : interval → interval,
    IsPL i ∧ Injective i ∧ range i = {p | interval.coord p ≤ t} ∧
      ∃ p ∈ interval.rim, interval.coord (i p) = t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : t + 0 ∈ Icc (0 : ℝ) 1 := (add_zero t).symm ▸ Ioo_subset_Icc_self ht
  have hi (p) : interval.coord (interval.affine t 0 h0 h1 p) = t * interval.coord p := add_zero _
  refine ⟨interval.affine t 0 h0 h1, interval.isPL_affine _ _,
    interval.affine_injective _ _ ht.1.ne',
      (range_subset_iff.2 fun p => ?_).antisymm fun p hp => ?_,
        interval.mk 1 ⟨zero_le_one, le_rfl⟩, (interval.mem_range_incl_iff _).2 (.inr rfl),
          (hi _).trans (mul_one t)⟩
  · exact (hi p).trans_le (mul_le_of_le_one_right ht.1.le (interval.coord_mem p).2)
  · exact ⟨interval.mk (interval.coord p / t) ⟨div_nonneg (interval.coord_mem p).1 ht.1.le,
      (div_le_one ht.1).2 hp⟩, interval.ext ((hi _).trans (mul_div_cancel₀ _ ht.1.ne'))⟩

/-- **Countably many fields split along a common level** of a piecewise-linear function, in every
interval. -/
theorem exists_common_level (S : SystemOfFields n) {X : Manifold k} {h : X → ℝ}
    (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h) (x : ℕ → S.Field X) {a b : ℝ} (hab : a < b) : ∃ t ∈ Ioo a b,
      ∀ (L : Manifold k) (i : L → X), IsPL i → Injective i → range i = {p | h p ≤ t} →
        ∀ m, ∃ y, S.Restricts i (x m) y := by
  choose T hT h using fun m => S.exists_isMeagre_restricts_sublevel _ hh (x m)
  obtain ⟨t, ht', ht⟩ := (isMeagre_iUnion hT).exists_mem_Ioo hab
  exact ⟨t, ht', fun L i hi hi' hr m => h m t (fun h => ht (mem_iUnion.2 ⟨m, h⟩)) L i hi hi' hr⟩

/-- **The levels along which a field does not split** can be any countable set of numbers between
`0` and `1`. -/
theorem exists_splits_level_iff_notMem {C : Set ℝ} (hC : C.Countable) (hC₀ : C ⊆ Ioo 0 1) :
    ∃ (S : SystemOfFields 1) (x : S.Field interval), ∀ t ∈ Ioo (0 : ℝ) 1,
      (∀ (L : Manifold 1) (i : L → interval), IsPL i → Injective i →
        range i = {p | interval.coord p ≤ t} → ∃ y, S.Restricts i x y) ↔ t ∉ C :=
  ⟨pointSets, exists_restricts_iff_notMem hC hC₀⟩

/-- **Countable sets of points form a system of fields**, where restriction is the preimage: for
instance, the rational points of the interval split along all irrational levels. -/
theorem exists_countableSets : ∃ (S : SystemOfFields 1)
    (φ : ∀ X : Manifold 1, S.Field X ≃ {P : Set X // P.Countable ∧ Disjoint P X.rim}),
      ∀ (X Z : Manifold 1) (f : Z → X), IsPL f → ∀ x z, S.Restricts f x z ↔
        (φ Z z).1 = f ⁻¹' (φ X x).1 :=
  ⟨pointSets, fun X => .subtypeEquivRight fun P => by simp, fun _ _ _ _ _ _ => .rfl⟩

/-! ### Labelled cells -/

section Cells

variable {O : Type} [Quiver.{0} O] [Quiver.HasInvolutiveReverse O]

/-- **Every morphism is a field on the interval**, whose ends are labelled by its source and
target. -/
theorem exists_bd_eq_of_hom {a b : O} (m : a ⟶ b) : ∃ x : (cells O).Field interval,
    (cells O).bd x =
      cellsZeroEquiv _ fun p => if interval.coord (interval.incl p) = 0 then a else b := by
  obtain ⟨x, ha, hb, -⟩ := interval.exists_cellField m
  obtain ⟨f, hf⟩ := (cellsZeroEquiv _).surjective ((cells O).bd x)
  refine ⟨x, hf ▸ congrArg _ (funext fun p => ?_)⟩
  have h := (((cells O).restricts_bd x).2.2 p).value
  rw [← hf] at h
  refine CellLabel.object.inj (O := O) (h.trans ?_)
  rcases (interval.mem_range_incl_iff _).1 (mem_range_self p) with h | h
  · rw [if_pos h, ha _ (by rw [h]; norm_num)]
  · rw [if_neg (by rw [h]; norm_num), hb _ (by rw [h]; norm_num)]

/-- **The direction of a label counts**: the reflection of the interval changes a field with one
point whose label is not its own reverse. -/
theorem exists_map_reflection_ne {a : O} {m : a ⟶ a} (hm : Quiver.reverse m ≠ m) :
    ∃ x : (cells O).Field interval, (cells O).map interval.reflection x ≠ x :=
  let ⟨x, _, _, hx⟩ := interval.exists_cellField m
  ⟨x, interval.map_reflection_ne hm hx⟩

end Cells

/-! ### Consequences of the laws -/

section Laws

variable (S : SystemOfFields n)

/-- **Restriction along other maps than piecewise-linear ones means nothing**: every system of
fields is one still if it is left out. -/
theorem exists_restricts_iff_isPL_and :
    ∃ (S' : SystemOfFields n) (φ : ∀ {k : ℕ} (X : Manifold k), S.Field X ≃ S'.Field X),
      ∀ {k l : ℕ} {Z : Manifold l} {X : Manifold k} (f : Z → X) (x : S.Field X) (z : S.Field Z),
        S'.Restricts f (φ X x) (φ Z z) ↔ IsPL f ∧ S.Restricts f x z :=
  ⟨S.plPart, fun _ => .refl _, fun _ _ _ => .rfl⟩

/-- On the empty manifold there is one field in the dimensions up to `n`, and none in larger
dimensions. -/
theorem nonempty_unique_field_iff (X : Manifold k) [hX : IsEmpty X] :
    Nonempty (Unique (S.Field X)) ↔ k ≤ n := by
  refine ⟨fun ⟨x⟩ => le_of_not_gt fun h => (S.isEmpty_field X h).false x.default, fun hk => ?_⟩
  obtain ⟨x⟩ := S.nonempty_field X hk hX
  refine ⟨⟨⟨x⟩, fun y => ?_⟩⟩
  have h : Manifold.IsSum (id : X → X) (id : X → X) :=
    ⟨isPL_id, isPL_id, injective_id, injective_id, Set.disjoint_left.2 fun p => hX.elim p,
      codisjoint_iff.2 (eq_univ_of_forall fun p => hX.elim p)⟩
  obtain ⟨z, hx, hy⟩ := S.exists_sum h x y
  exact (S.restricts_unique hy (S.restricts_id z)).trans
    (S.restricts_unique (S.restricts_id z) hx)

/-- **The summands of a disjoint union are cut out by a level** of a piecewise-linear function, so
that the law on levels already gives the restrictions of a field to them. -/
theorem exists_level_eq_summand {X Y Z : Manifold k} {i : X → Z} {j : Y → Z}
    (h : Manifold.IsSum i j) : ∃ u : Z → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) u ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, range i = {p | u p ≤ t} := by
  have hc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} (q : (univ : Set ℝ)) :
      IsPL fun _ : P => q := isPL_of_affine continuous_const (AffineMap.const ℝ _ q.1) fun _ => rfl
  obtain ⟨u, hu, hi, hj⟩ := PLTopology.IsSum.exists_desc h (hc ⟨0, trivial⟩) (hc ⟨1, trivial⟩)
  refine ⟨fun p => u p, hu, fun t ht => Set.ext fun p => ?_⟩
  rcases PLTopology.IsSum.exists_left_or_right h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · simp [hi, ht.1.le]
  · simp [hj, ht.2, PLTopology.IsSum.left_ne_right h]

/-- The fields on a disjoint union are the pairs of fields. -/
theorem existsUnique_sum {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
    (x : S.Field X) (y : S.Field Y) : ∃! z, S.Restricts i z x ∧ S.Restricts j z y :=
  let ⟨z, hz⟩ := S.exists_sum h x y
  ⟨z, hz, fun _ h' => S.eq_of_restricts_summands h h'.1 h'.2 hz.1 hz.2⟩

/-- **Gluing**: the fields on `X` that can be glued, in a unique way, are those whose restrictions
to the two copies of the seam exist and agree. -/
theorem existsUnique_glue_iff {X W : Manifold (k + 1)} (g : Gluing X W) (x : S.Field X) :
    (∃! w, S.Restricts g.proj w x) ↔
      ∃ y, S.Restricts (X.incl ∘ g.fst) x y ∧ S.Restricts (X.incl ∘ g.snd) x y :=
  ⟨fun h => (S.exists_restricts_proj_iff g x).1 h.exists, fun h =>
    let ⟨w, hw⟩ := (S.exists_restricts_proj_iff g x).2 h
    ⟨w, hw, fun _ hw' => S.eq_of_restricts_surjective g.proj_surjective hw' hw⟩⟩

/-- **Gluing is surjective up to extended isotopy**, for fields whose boundary splits. -/
theorem exists_extendedIsotopic_glue {X W : Manifold (k + 1)} (g : Gluing X W) (w : S.Field W)
    {R : Manifold k} {r : R → X.boundary} (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range g.fst ∪ range g.snd)ᶜ)
    (hw : ∃ c, S.Restricts (g.proj ∘ X.incl ∘ r) w c) :
    ∃ w' x, ExtendedIsotopic S w w' ∧ S.Restricts g.proj w' x :=
  let ⟨w', x, hx, hw'⟩ := S.exists_eqvGen_glue g w R r hr hr' h hw
  ⟨w', x, hw', hx⟩

/-- **After a homeomorphism every field splits along a given cut**, also if its boundary value does
not; the homeomorphism can be chosen close to the identity. -/
theorem exists_restricts_map {X W : Manifold (k + 1)} (g : Gluing X W) (w : S.Field W) {ε : ℝ}
    (hε : 0 < ε) : ∃ e : W.Homeo W, (∀ p, dist (e p) p < ε) ∧
      ∃ x, S.Restricts g.proj (S.map e w) x := by
  obtain ⟨e, x, he, hx⟩ := S.exists_splitting_near g w ε hε
  refine ⟨e.symm, fun p => ?_, x, ?_⟩
  · simpa [dist_comm] using he (e.symm p)
  · exact S.restricts_of_comp g.isPL_proj (S.restricts_map_symm e.symm w) hx

/-- The boundary value of a glued field only depends on the boundary value of the field. -/
theorem bd_glue_eq {X W : Manifold (k + 1)} (g : Gluing X W) {w w' : S.Field W} {x x' : S.Field X}
    (h : S.Restricts g.proj w x) (h' : S.Restricts g.proj w' x') (hb : S.bd x = S.bd x') :
    S.bd w = S.bd w' :=
  (S.restricts_incl_iff.1 (S.restricts_boundary_glue g h h' (hb ▸ S.restricts_bd x)
    (S.restricts_bd x') (S.restricts_bd w))).symm

/-- **Fields can be doubled**: if `D` consists of two copies of `M` that meet in the boundary, every
field on `M` can be pulled back along the map that folds `D`. -/
theorem exists_restricts_double {M D : Manifold (k + 1)} {a b : M → D}
    (h : PLTopology.IsCover a b (id : M.boundary → M.boundary) id) {f : D → M}
    (ha : ∀ p, f (a p) = p) (hb : ∀ p, f (b p) = p) (x : S.Field M) : ∃ d, S.Restricts f x d := by
  obtain ⟨Z, i, j, hij⟩ := PLTopology.exists_isSum M M
  obtain ⟨z, hz, hz'⟩ := S.exists_sum hij x x
  have hx : S.Restricts (i ∘ M.incl) z (S.bd x) := S.restricts_comp hz (S.restricts_bd x)
  have hx' : S.Restricts (j ∘ M.incl) z (S.bd x) := S.restricts_comp hz' (S.restricts_bd x)
  obtain ⟨d, hd⟩ := S.exists_glue (PLTopology.gluingOfCover hij h) z _ hx hx'
  have hi : (f ∘ (PLTopology.gluingOfCover hij h).proj) ∘ i = id := funext fun p =>
    (congrArg f (PLTopology.gluingOfCover_proj_left hij h p)).trans (ha p)
  have hj : (f ∘ (PLTopology.gluingOfCover hij h).proj) ∘ j = id := funext fun p =>
    (congrArg f (PLTopology.gluingOfCover_proj_right hij h p)).trans (hb p)
  exact ⟨d, S.restricts_glue _ hd
    (S.restricts_sum hij hz hz' (hi ▸ S.restricts_id x) (hj ▸ S.restricts_id x))⟩

/-- **Product fields on `Y × [0, 1]`**: every field has a product field on the honest product, which
is not pinched over the boundary of `Y` either; over an interval this is a square. -/
theorem exists_restricts_of_plHomeo_prod {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y}
    (hk : k < n) (e : PLHomeo E.carrier (Y.carrier ×ˢ Icc (0 : ℝ) 1)) (he : ∀ x, (e x).1.1 = π x)
    (y : S.Field Y) : ∃ x, S.Restricts π y x := by
  obtain ⟨h, ⟨u, hu, hu'⟩, hπ⟩ := exists_plHomeo_prod_iff.2 ⟨e, he⟩
  exact S.exists_productField hk h hu hu' (.inl fun y _ => hπ y) y

/-- A product field restricts to the given field along every piecewise-linear section. -/
theorem restricts_section {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y} {y : S.Field Y}
    {x : S.Field E} (h : S.Restricts π y x) {s : Y → E} (hs : IsPL s) (hsp : ∀ p, π (s p) = p) :
    S.Restricts s x y := by
  refine S.restricts_of_comp hs h ?_
  rw [show π ∘ s = id from funext hsp]
  exact S.restricts_id y

/-- A homeomorphism `f` of the products that preserves the fibres takes the product field of `y` to
that of the image of `y`. -/
theorem restricts_map_map {Y Y' : Manifold k} {E E' : Manifold (k + 1)} {π : E → Y} {π' : E' → Y'}
    {y : S.Field Y} {x : S.Field E} (h : S.Restricts π y x) {f : E.Homeo E'} {g : Y.Homeo Y'}
    (hfg : ∀ p, π' (f p) = g (π p)) : S.Restricts π' (S.map g y) (S.map f x) := by
  have h' := S.restricts_comp (S.restricts_comp (S.restricts_map g y) h) (S.restricts_map_symm f x)
  have : (g ∘ π) ∘ PLHomeo.symm f = π' := funext fun p => by
    rw [comp_apply, comp_apply, ← hfg, PLHomeo.apply_symm_apply]
  exact this ▸ h'

/-- A collar map is defined on every field that restricts to the base of the collar. -/
theorem exists_collarImage {M : Manifold (k + 1)} (C : CollaringHomeo M) {x : S.Field M}
    {y : S.Field C.glue.seam} (hy : S.Restricts (M.incl ∘ C.base) x y) :
    ∃ x' e, S.Restricts C.proj y e ∧ S.Restricts (C.glue.proj ∘ C.inl) x' x ∧
      S.Restricts (C.glue.proj ∘ C.inr) x' e := by
  have hk : k < n := by
    by_contra h
    exact (S.isEmpty_field M (by omega)).false x
  obtain ⟨e, he⟩ := S.exists_restricts_product hk (.inr C.isIntervalProduct_proj) y
  obtain ⟨z, hx, hz⟩ := S.exists_sum C.isSum x e
  obtain ⟨s, hs', hs⟩ := PLTopology.exists_lift C.isSum.isPL_right C.isSum.injective_right
    (C.sum.isPL_incl.comp C.glue.isPL_snd) fun p => (C.exists_inr_eq p).imp fun _ h => h.1
  have hsy (p) : C.proj (s p) = p := by
    obtain ⟨e, he, hp⟩ := C.exists_inr_eq p
    rwa [C.isSum.injective_right ((hs p).trans he.symm)]
  obtain ⟨x', hx'⟩ := S.exists_glue C.glue z y
    ((show C.inl ∘ M.incl ∘ C.base = C.sum.incl ∘ C.glue.fst from funext C.inl_base) ▸
      S.restricts_comp hx hy)
    ((show C.inr ∘ s = C.sum.incl ∘ C.glue.snd from funext hs) ▸
      S.restricts_comp hz (restricts_section S he hs' hsy))
  exact ⟨x', e, he, S.restricts_comp hx' hx, S.restricts_comp hx' hz⟩

theorem exists_isCollarImage {M : Manifold (k + 1)} (C : CollaringHomeo M) {x : S.Field M}
    {y : S.Field C.glue.seam} (hy : S.Restricts (M.incl ∘ C.base) x y) :
    ∃ x', IsCollarImage S x x' :=
  let ⟨x', e, he⟩ := exists_collarImage S C hy
  ⟨x', C, y, e, hy, he⟩

/-- **Collar maps are maps**: a collaring homeomorphism takes a field that restricts to the base of
the collar to exactly one field. -/
theorem existsUnique_collarImage {M : Manifold (k + 1)} (C : CollaringHomeo M) {x : S.Field M}
    {y : S.Field C.glue.seam} (hy : S.Restricts (M.incl ∘ C.base) x y) :
    ∃! x', ∃ e, S.Restricts C.proj y e ∧ S.Restricts (C.glue.proj ∘ C.inl) x' x ∧
      S.Restricts (C.glue.proj ∘ C.inr) x' e := by
  obtain ⟨x', e, he⟩ := exists_collarImage S C hy
  refine ⟨x', ⟨e, he⟩, fun x'' ⟨e', he', hl, hr⟩ => ?_⟩
  obtain ⟨z, hx, hz⟩ := S.exists_sum C.isSum x e
  rw [S.restricts_unique he' he.1] at hr
  exact S.eq_of_restricts_surjective C.glue.proj_surjective
    (S.restricts_sum C.isSum hx hz hl hr) (S.restricts_sum C.isSum hx hz he.2.1 he.2.2)

/-- **A field is a part of its collar image**: the homeomorphism squeezes `M` into itself. -/
theorem exists_restricts_injective {M : Manifold (k + 1)} {x x' : S.Field M}
    (h : IsCollarImage S x x') : ∃ f : M → M, IsPL f ∧ Injective f ∧ S.Restricts f x' x := by
  obtain ⟨C, y, e, -, -, hl, -⟩ := h
  obtain ⟨ρ, hρ, -⟩ := exists_collapse_homotopicRel C
  exact ⟨_, C.glue.isPL_proj.comp C.isSum.isPL_left, LeftInverse.injective hρ, hl⟩

/-- **Collar maps can be undone** by an extended isotopy, though a function on the interval need not
be a collar image of its collar images, by `isCollarImage_coord`. -/
theorem extendedIsotopic_of_isCollarImage {M : Manifold (k + 1)} {x x' : S.Field M}
    (h : IsCollarImage S x x') : ExtendedIsotopic S x' x :=
  .symm _ _ (.rel _ _ (.inr h))

/-- The collar image of a field is obtained by collapsing the collar. -/
theorem exists_restricts_collapse {M : Manifold (k + 1)} {x x' : S.Field M}
    (h : IsCollarImage S x x') :
    ∃ ρ : M → M, (∀ b, ρ (M.incl b) = M.incl b) ∧ S.Restricts ρ x x' :=
  SystemOfFields.exists_restricts_collapse h

/-- **Extended isotopies keep the boundary value.** -/
theorem bd_eq_of_extendedIsotopic {M : Manifold (k + 1)} {x x' : S.Field M}
    (h : ExtendedIsotopic S x x') : S.bd x = S.bd x' :=
  SystemOfFields.bd_eq_of_extendedIsotopic h

end Laws

/-! ### Linear combinations -/

section Linear

universe w

variable (S : SystemOfFields n) (K : Type w) [CommRing K]

/-- **Linear combinations of fields on a disjoint union** are the tensor product of those on the
summands, for given boundary values; a field is the tensor product of its restrictions. -/
theorem exists_combinations_sum {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z}
    {i' : X.boundary → Z.boundary} {j' : Y.boundary → Z.boundary} (h : Manifold.IsSum i j)
    (h' : Manifold.IsSum i' j') (hi : ∀ p, Z.incl (i' p) = i (X.incl p))
    (hj : ∀ p, Z.incl (j' p) = j (Y.incl p)) {b : S.Field Z.boundary} {c : S.Field X.boundary}
    {d : S.Field Y.boundary} (hc : S.Restricts i' b c) (hd : S.Restricts j' b d) :
    ∃ e : S.Combinations K b ≃ₗ[K] S.Combinations K c ⊗[K] S.Combinations K d,
      ∀ x y z, S.Restricts i z.1 x.1 → S.Restricts j z.1 y.1 →
        e (.single z 1) = .single x 1 ⊗ₜ .single y 1 :=
  ⟨S.combinationsSumEquiv K h h' hi hj hc hd, fun _ _ _ hx hy =>
    S.combinationsSumEquiv_single K h h' hi hj hc hd hx hy 1⟩

open scoped Classical in
/-- **Gluing is an injective linear map** on the direct sum over the fields on the seam. -/
theorem exists_glue_injective {X W : Manifold (k + 1)} (g : Gluing X W) :
    ∃ f : (⨁ y : S.Field g.seam, S.SeamField g y →₀ K) →ₗ[K] S.Field W →₀ K, Injective f ∧
      ∀ (y) (x : S.SeamField g y) (w), S.Restricts g.proj w x.1 →
        f (DirectSum.lof K _ (fun y => S.SeamField g y →₀ K) y (.single x 1)) = .single w 1 :=
  ⟨S.glueCombinations K g, S.glueCombinations_injective K g, fun _ _ _ hw =>
    S.glueCombinations_lof_single K g hw 1⟩

end Linear

/-! ### Constant maps -/

/-- **Constant maps do not form a system of fields**: on two points there are further pairs of
fields. -/
theorem not_exists_constants (S : SystemOfFields 0) (T : Type) [Nontrivial T] :
    ¬∃ φ : ∀ X : Manifold 0, S.Field X ≃ {x : X → T // ∀ p q, x p = x q},
      ∀ (X Z : Manifold 0) (f : Z → X), IsPL f → ∀ x z,
        S.Restricts f x z ↔ (φ Z z).1 = (φ X x).1 ∘ f := by
  rintro ⟨φ, hφ⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  obtain ⟨Z, i, j, hij⟩ := PLTopology.exists_isSum point point
  obtain ⟨z, hz, hz'⟩ := S.exists_sum hij ((φ point).symm ⟨fun _ => a, fun _ _ => rfl⟩)
    ((φ point).symm ⟨fun _ => b, fun _ _ => rfl⟩)
  rw [hφ _ _ _ hij.isPL_left, Equiv.apply_symm_apply] at hz
  rw [hφ _ _ _ hij.isPL_right, Equiv.apply_symm_apply] at hz'
  exact hab ((congrFun hz point.mk).trans (((φ Z z).2 _ _).trans (congrFun hz' point.mk).symm))

end PLBlob.PLFieldsSanity

end
