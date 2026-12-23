import Canon.Skein.Teichmuller.Decorated
import Canon.Lemmas.Skein.Teichmuller.TorusTwist
import Canon.Topology.MappingClassGroup.CentralExtension.Sanity

noncomputable section

open Set unitInterval CombinatorialTriangulation PuncturedSurface
open PuncturedSurface.DecoratedIdealTriangulation

namespace SkeinTeichmullerDecoratedSanity

open TorusTriangulation
open Topology (IsEmbedding)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

theorem triangleEdge_apply_add_two (i : Fin 3) (t : I) : (triangleEdge i t).1 (i + 2) = 0 := by
  have h1 : i + 2 ≠ i := by revert i; decide
  have h2 : i + 2 ≠ i + 1 := by revert i; decide
  simp [triangleEdge, h1, h2]

theorem eqvGen_eq_iff {α : Type*} {r : α → α → Prop} {p : α} (hr : ∀ x y, r x y → x ≠ p ∧ y ≠ p)
    {a b : α} (hab : Relation.EqvGen r a b) : a = p ↔ b = p := by
  induction hab with
  | rel x y hxy => exact iff_of_false (hr x y hxy).1 (hr x y hxy).2
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A point of a face with no zero coordinate is glued to no other point. -/
theorem toFun_eq_of_interior {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) {p q : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}
    (h : T.toFun q = T.toFun p) (hp : ∀ j, p.2.1.1 j ≠ 0) : q = p := by
  have off : ∀ z : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1},
      (∃ i t, z.2.1 = triangleEdge i t) → z ≠ p := by
    rintro z ⟨i, t, hz⟩ rfl
    exact hp (i + 2) (by rw [hz]; exact triangleEdge_apply_add_two i t)
  refine (eqvGen_eq_iff (fun x y hxy => ?_) ((T.apply_eq_iff q p).1 h)).2 rfl
  obtain ⟨-, -, i, j, t, -, -, -, hx, -, hy⟩ := hxy
  exact ⟨off x ⟨i, t, hx⟩, off y ⟨j, _, hy⟩⟩

/-- The test point `(1/2, 1/3, 1/6)` of the ideal triangle. -/
def pt : ↥idealTriangle :=
  ⟨⟨![1 / 2, 1 / 3, 1 / 6], fun j => by fin_cases j <;> norm_num,
    by norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]⟩,
    fun j => by fin_cases j <;> norm_num⟩

theorem pt_ne_zero (j : Fin 3) : pt.1.1 j ≠ 0 := by fin_cases j <;> norm_num [pt]

theorem pt_injective : Function.Injective pt.1.1 := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | norm_num [pt, Matrix.cons_val] at h

/-- Decorated faces of one triangulation agreeing at `pt` have the same face and corner. -/
theorem eq_of_decoratedFace_pt {T : S.IdealTriangulation} {c c' : T.1.Face → Fin 3}
    {f g : T.1.Face} (h : (⟨T, c⟩ : S.DecoratedIdealTriangulation).decoratedFace f pt =
      (⟨T, c'⟩ : S.DecoratedIdealTriangulation).decoratedFace g pt) : f = g ∧ c f = c' g := by
  have hq := toFun_eq_of_interior T.2 h fun j => pt_ne_zero (j - c' g)
  have hfg : f = g := congrArg Sigma.fst hq
  have h3 : pt.1.1 (c f - c f) = pt.1.1 (c g - c' g) := congrArg (fun z => z.2.1.1 (c z.1)) hq
  have h4 := pt_injective h3
  refine ⟨hfg, ?_⟩
  subst hfg
  exact sub_eq_zero.1 (by simpa using h4.symm)

/-- Distinct faces give distinct decorated triangles. -/
theorem decoratedFace_injective (τ : S.DecoratedIdealTriangulation) :
    Function.Injective τ.decoratedFace := fun _ _ h =>
  (eq_of_decoratedFace_pt (T := τ.triangulation) (congrFun h pt)).1

/-- The vertex `v_k` of the decorated triangle of `f` is the corner `k_f` of the face. -/
theorem decoratedFace_vertex (τ : S.DecoratedIdealTriangulation) (f : τ.triangulation.1.Face)
    (x : ↥idealTriangle) : ∃ y, τ.decoratedFace f x = τ.triangulation.2.toFun ⟨f, y⟩ ∧
      ∀ k, y.1.1 (τ.cornerVertex f k) = x.1.1 k :=
  ⟨_, rfl, fun k => by simp [cornerVertex]⟩

/-- The arc `k^t` is opposite the corner `k_t`: its side misses the vertex `k_t`. -/
theorem arcSide_opposite (τ : S.DecoratedIdealTriangulation) (t : τ.triangulation.1.Face)
    (k : Fin 3) : ∀ x ∈ idealTriangleSide (τ.arcSide t k), x.1 (τ.cornerVertex t k) = 0 := by
  rintro x ⟨-, hx⟩
  have e : ∀ c k : Fin 3, c + k + 1 + 2 = c + k := by decide
  simp only [arcSide, cornerVertex] at hx ⊢
  rwa [e] at hx

/-- `0_t` is the distinguished corner and `0_t, 1_t, 2_t` run counter-clockwise
(`v_i ↦ v_{i+1}`). -/
theorem cornerVertex_succ (τ : S.DecoratedIdealTriangulation) (t : τ.triangulation.1.Face) :
    τ.cornerVertex t 0 = τ.corner t ∧ ∀ k, τ.cornerVertex t (k + 1) = τ.cornerVertex t k + 1 :=
  ⟨add_zero _, fun _ => (add_assoc _ _ _).symm⟩

theorem fin3_add_three (a : Fin 3) : a + 1 + 1 + 1 = a := by revert a; decide

/-- `τ̇` has one decorated triangle per face. -/
theorem ncard_triangles (τ : S.DecoratedIdealTriangulation) :
    τ.triangles.ncard = Nat.card τ.triangulation.1.Face :=
  Set.ncard_range_of_injective (decoratedFace_injective τ)

/-- A decorated move replaces the arc `e`: `τ` is never obtained from itself on the same faces. -/
theorem not_isDecoratedFlip_self (τ : S.DecoratedIdealTriangulation)
    (x y : τ.triangulation.1.Face) : ¬ τ.IsDecoratedFlip τ x y x y :=
  fun h => h.2.2.2.2.1 (τ.arc x 0) rfl

/-- A homeomorphism isotopic to the identity in the sense of `Homeomorph.IsotopicB` is isotopic to
it through the group of all homeomorphisms, and conversely. -/
theorem isotopicThrough_top_iff {X : Type*} [TopologicalSpace X] {h : X ≃ₜ X} :
    Homeomorph.IsotopicThrough ⊤ h 1 ↔ (Homeomorph.refl X).IsotopicB h := by
  constructor
  · intro H
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 H.symm
    refine ⟨⟨⟨F, h0, h1⟩, fun t => ?_⟩⟩
    obtain ⟨k, -, hk⟩ := hF t
    have hk' := k.isHomeomorph
    rw [funext hk] at hk'
    exact hk'
  · rintro ⟨F⟩
    refine Homeomorph.IsotopicThrough.symm ?_
    refine Homeomorph.isotopicThrough_iff.2 ⟨F.toContinuousMap, F.apply_zero, F.apply_one,
      fun t => ?_⟩
    exact ⟨(F.prop t).homeomorph, trivial, fun _ => rfl⟩

/-- An orientation-preserving homeomorphism isotopic to the identity does not move the class of
a d.i.t. of `(S, o)`. -/
theorem mk_smul_of_isotopic {o : DiscOrientation S.carrier}
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}) {h : o.orientationPreserving}
    (hh : (Homeomorph.refl _).IsotopicB h.1) :
    homeomorphAction o h (Quot.mk _ τ) = Quot.mk _ τ :=
  (Quot.sound ⟨h.1, isotopicThrough_top_iff.2 hh, Equiv.refl _, τ.1.isCarriedBy_smul h.1⟩).symm

/-- Relabelling faces and reparametrising each decorated triangle by side-preserving
homeomorphisms does not change the class. -/
theorem mk_eq_of_reparametrise {o : DiscOrientation S.carrier}
    {τ τ' : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}}
    (ν : τ.1.triangulation.1.Face ≃ τ'.1.triangulation.1.Face)
    (φ : τ.1.triangulation.1.Face → ↥idealTriangle ≃ₜ ↥idealTriangle)
    (hφ : ∀ f x j, (φ f x).1.1 j = 0 ↔ x.1.1 j = 0)
    (e : ∀ f, τ'.1.decoratedFace (ν f) = τ.1.decoratedFace f ∘ φ f) :
    (Quot.mk _ τ : S.DecoratedTriangulations o) = Quot.mk _ τ' :=
  Quot.sound ⟨1, Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _), ν, fun f => ⟨φ f, hφ f, by rw [e]; rfl⟩⟩

/-- A mapping class `[g]` moves the class of `τ` to that of `g • τ`, again positive. -/
theorem mappingClassAction_mk {o : DiscOrientation S.carrier} (g : o.orientationPreserving)
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}) :
    ∃ hg : (g.1 • τ.1).IsPositive o,
      mappingClassAction o (QuotientGroup.mk g) (Quot.mk _ τ) = Quot.mk _ ⟨g.1 • τ.1, hg⟩ :=
  ⟨_, rfl⟩

/-- The disc `idealTriangleDisc` is counter-clockwise: its first parameter runs toward `v₁`,
so at `(1, 0)` it is nearer `v₁` than `v₂`. -/
theorem idealTriangleDisc_one_zero :
    (idealTriangleDisc (1, 0)).1.1 2 < (idealTriangleDisc (1, 0)).1.1 1 := by
  simp [idealTriangleDisc]; norm_num

/-- The decorated triangles of `g • τ` are the images `g ∘ t` of those of `τ`. -/
theorem triangles_smul (g : S.carrier ≃ₜ S.carrier) (τ : S.DecoratedIdealTriangulation) :
    (g • τ).triangles = (fun t => ⇑g ∘ t) '' τ.triangles :=
  Set.range_comp (fun t => ⇑g ∘ t) τ.decoratedFace

/-- The triangle `f` of a positive d.i.t. `τ`, up to isotopy, among the triangles of its class. -/
def classFace {o : DiscOrientation S.carrier}
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o})
    (f : τ.1.triangulation.1.Face) : classTriangles (Quot.mk _ τ : S.DecoratedTriangulations o) :=
  ⟨Quot.mk _ ⟨τ, f⟩, rfl⟩

/-- The mapping class of `g` sends the triangle `f` of `τ` to the triangle `f` of a positive
d.i.t. in the image class whose parametrisation is `g ∘ t_f`, distinguished corner on distinguished
corner. -/
theorem triangleMap_mk {o : DiscOrientation S.carrier} (g : o.orientationPreserving)
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o})
    (f : τ.1.triangulation.1.Face) :
    (triangleMap o (QuotientGroup.mk g) (Quot.mk _ τ) (classFace τ f)).1 =
        (classFace (smulPositive g τ) f).1 ∧
      (smulPositive g τ).1.decoratedFace f = ⇑g.1 ∘ τ.1.decoratedFace f :=
  ⟨rfl, rfl⟩

/-- The induced map `m : τ̇ → m(τ̇)` of a mapping class is a bijection. -/
theorem triangleMap_bijective {o : DiscOrientation S.carrier}
    (m : o.orientationPreserving ⧸ Homeomorph.isotopicToOne o.orientationPreserving)
    (x : S.DecoratedTriangulations o) : Function.Bijective (triangleMap o m x) :=
  (triangleMap o m x).bijective

/-- The induced map of the unit mapping class fixes every triangle. -/
theorem triangleMap_one {o : DiscOrientation S.carrier} (x : S.DecoratedTriangulations o)
    (t : classTriangles x) : (triangleMap o 1 x t).1 = t.1 :=
  DFunLike.congr_fun (map_one (triangleAction o)) t.1

/-- The induced maps compose: the map of `m n` at `x` is the map of `n` at `x` followed by the map
of `m` at `n(x)`. -/
theorem triangleMap_mul {o : DiscOrientation S.carrier}
    (m n : o.orientationPreserving ⧸ Homeomorph.isotopicToOne o.orientationPreserving)
    (x : S.DecoratedTriangulations o) (t : classTriangles x) :
    (triangleMap o (m * n) x t).1 =
      (triangleMap o m _ (triangleMap o n x t)).1 :=
  DFunLike.congr_fun (map_mul (triangleAction o) m n) t.1

/-- A homeomorphism that carries a positive disc `φ` to its mirror image `φ ∘ swap` reverses the
orientation: it is not in `o.orientationPreserving`. -/
theorem not_mem_orientationPreserving_of_comp_eq {X : Type*} [TopologicalSpace X]
    {o : DiscOrientation X} {h : X ≃ₜ X} {φ : C(I × I, X)} (hφ : φ ∈ o.discs)
    (e : (h : C(X, X)).comp φ = φ.comp ⟨Prod.swap, continuous_swap⟩) :
    h ∉ o.orientationPreserving :=
  fun hh => o.swap_notMem φ hφ (e ▸ (hh φ).2 hφ)

/-- The reflection `x ↦ (j ↦ x_{-j})` of the triangle, exchanging `v₁` and `v₂`. -/
def reflect : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)) where
  toFun x := ⟨fun j => x.1 (-j), fun _ => x.2.1 _, by
    rw [← x.2.2]; exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun j => (continuous_apply (-j)).comp continuous_subtype_val

theorem reflect_reflect (x : stdSimplex ℝ (Fin 3)) : reflect (reflect x) = x :=
  Subtype.ext (funext fun j => by simp [reflect])

theorem reflect_triangleEdge (i : Fin 3) (t : I) :
    reflect (triangleEdge i t) = triangleEdge (-i - 1) (σ t) := by
  refine Subtype.ext (funext fun j => ?_)
  have h1 : (-1 : Fin 3) = 2 := rfl
  have h2 : (-2 : Fin 3) = 1 := rfl
  fin_cases i <;> fin_cases j <;> simp [reflect, triangleEdge, Pi.single_apply, h1, h2]

/-- The involution `i ↦ -i - 1` of the sides. -/
def sideFlip : Fin 3 ≃ Fin 3 := ⟨fun i => -i - 1, fun i => -i - 1, by decide, by decide⟩

theorem sideFlip_sideFlip (i : Fin 3) : -(-i - 1) - 1 = i := by revert i; decide

/-- The mirror of `Δ`: side `i` of a face is its side `-i - 1`. -/
def mirrorΔ (Δ : CombinatorialTriangulation) : CombinatorialTriangulation where
  Edge := Δ.Edge
  Face := Δ.Face
  side f i := Δ.side f (-i - 1)
  card_side e := by
    rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl _) sideFlip)
      (p := fun p : Δ.Face × Fin 3 => Δ.side p.1 (-p.2 - 1) = e)
      (q := fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e) fun _ => Iff.rfl)]
    exact Δ.card_side e

/-- The reflection of every face. -/
def reflectCut (Δ : CombinatorialTriangulation) : Δ.CutSurface ≃ₜ Δ.CutSurface where
  toFun p := ⟨p.1, reflect p.2.1, fun j => p.2.2 (-j)⟩
  invFun p := ⟨p.1, reflect p.2.1, fun j => p.2.2 (-j)⟩
  left_inv _ := Sigma.ext rfl (heq_of_eq (Subtype.ext (reflect_reflect _)))
  right_inv _ := Sigma.ext rfl (heq_of_eq (Subtype.ext (reflect_reflect _)))
  continuous_toFun := continuous_sigma fun f => (@continuous_sigmaMk Δ.Face
    (fun _ => {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) _ f).comp
      (Continuous.subtype_mk (reflect.continuous.comp continuous_subtype_val) _)
  continuous_invFun := continuous_sigma fun f => (@continuous_sigmaMk Δ.Face
    (fun _ => {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) _ f).comp
      (Continuous.subtype_mk (reflect.continuous.comp continuous_subtype_val) _)

theorem reflectCut_reflectCut {Δ : CombinatorialTriangulation} (p : Δ.CutSurface) :
    reflectCut Δ (reflectCut Δ p) = p := (reflectCut Δ).left_inv p

section Mirror

variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (F : α → β)
    (hF : ∀ a b, r a b → s (F a) (F b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (F a) (F b) := by
  induction h with
  | rel a b h => exact .rel _ _ (hF a b h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The gluing relation of the ideal realizations of `Δ`. -/
def glueRel (Δ : CombinatorialTriangulation) (x y : Δ.CutSurface) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧
    x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

theorem glue_mirror_iff (a b : Δ.CutSurface) :
    glueRel (mirrorΔ Δ) a b ↔ glueRel Δ (reflectCut Δ a) (reflectCut Δ b) := by
  constructor
  · rintro ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩
    refine ⟨f, g, -i - 1, -j - 1, σ t, fun he => hne ?_, hs, ha, ?_, hb, ?_⟩
    · obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      exact Prod.ext rfl (by rw [← sideFlip_sideFlip i, ← sideFlip_sideFlip j, he'])
    · change reflect a.2.1 = _; rw [hta, reflect_triangleEdge]
    · change reflect b.2.1 = _; rw [htb, reflect_triangleEdge, symm_symm]
  · rintro ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩
    refine ⟨f, g, -i - 1, -j - 1, σ t, fun he => hne ?_, ?_, ha, ?_, hb, ?_⟩
    · obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      exact Prod.ext rfl (by rw [← sideFlip_sideFlip i, ← sideFlip_sideFlip j, he'])
    · change Δ.side f (-(-i - 1) - 1) = Δ.side g (-(-j - 1) - 1)
      rwa [sideFlip_sideFlip, sideFlip_sideFlip]
    · rw [← reflect_reflect a.2.1]
      rw [show reflect a.2.1 = (reflectCut Δ a).2.1 from rfl, hta, reflect_triangleEdge]
    · rw [← reflect_reflect b.2.1]
      rw [show reflect b.2.1 = (reflectCut Δ b).2.1 from rfl, htb, reflect_triangleEdge, symm_symm]

/-- The mirror realization: every face reflected, side `i` relabelled `-i - 1`. -/
def mirrorRealization (T : Δ.IdealRealization X) : (mirrorΔ Δ).IdealRealization X where
  toFun := T.toFun.comp (reflectCut Δ : C(Δ.CutSurface, Δ.CutSurface))
  isQuotientMap := T.isQuotientMap.comp (reflectCut Δ).isQuotientMap
  apply_eq_iff x y := by
    change T.toFun (reflectCut Δ x) = T.toFun (reflectCut Δ y) ↔
      Relation.EqvGen (glueRel (mirrorΔ Δ)) x y
    rw [T.apply_eq_iff]
    change Relation.EqvGen (glueRel Δ) _ _ ↔ _
    constructor
    · intro h
      have := eqvGen_map (reflectCut Δ) (fun a b hab =>
        (glue_mirror_iff (reflectCut Δ a) (reflectCut Δ b)).2
          (by rwa [reflectCut_reflectCut, reflectCut_reflectCut])) h
      have hR : ∀ p : (mirrorΔ Δ).CutSurface, reflectCut Δ (reflectCut Δ p) = p :=
        reflectCut_reflectCut
      rwa [hR, hR] at this
    · exact eqvGen_map (reflectCut Δ) fun a b hab => (glue_mirror_iff a b).1 hab

theorem edge_mirrorRealization (T : Δ.IdealRealization X) (e : Δ.Edge) :
    (mirrorRealization T).edge e = T.edge e := by
  ext z
  constructor
  · rintro ⟨x, rfl, i, t, hs, ht⟩
    exact ⟨reflectCut Δ x, rfl, -i - 1, σ t, hs, by
      change reflect x.2.1 = _; rw [ht, reflect_triangleEdge]⟩
  · rintro ⟨x, rfl, i, t, hs, ht⟩
    refine ⟨reflectCut Δ x, by
      change T.toFun (reflectCut Δ (reflectCut Δ x)) = _; rw [reflectCut_reflectCut],
      -i - 1, σ t, ?_, ?_⟩
    · change Δ.side x.1 (-(-i - 1) - 1) = e; rwa [sideFlip_sideFlip]
    · change reflect x.2.1 = _; rw [ht, reflect_triangleEdge]

end Mirror

/-- The reflection of the triangle exchanges the two sides of the disc `idealTriangleDisc`. -/
theorem reflect_idealTriangleDisc (p : I × I) :
    reflect (idealTriangleDisc p).1 = (idealTriangleDisc p.swap).1 := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases j <;> simp [reflect, idealTriangleDisc]; ring

/-- The mirror of `τ` (every face reflected, same corners). -/
def mirror (τ : S.DecoratedIdealTriangulation) : S.DecoratedIdealTriangulation :=
  ⟨⟨mirrorΔ τ.triangulation.1, mirrorRealization τ.triangulation.2⟩, τ.corner⟩

/-- A face of the mirror is the mirror image `φ ∘ swap` of the face disc. -/
theorem faceDisc_mirror (τ : S.DecoratedIdealTriangulation) (f : τ.triangulation.1.Face) :
    (mirror τ).faceDisc f = (τ.faceDisc f).comp ⟨Prod.swap, continuous_swap⟩ :=
  ContinuousMap.ext fun p => congrArg τ.triangulation.2.toFun
    (Sigma.ext rfl (heq_of_eq (Subtype.ext (reflect_idealTriangleDisc p))))

/-- A d.i.t. and its mirror are never both positive: `IsPositive o` selects one orientation. -/
theorem not_isPositive_mirror {o : DiscOrientation S.carrier} (τ : S.DecoratedIdealTriangulation)
    (hτ : τ.IsPositive o) (f : τ.triangulation.1.Face) : ¬ (mirror τ).IsPositive o :=
  fun h => o.swap_notMem _ (hτ f) (faceDisc_mirror τ f ▸ h f)

/-- The mirror of `τ` is positive for `o` exactly when the mirror image `φ ∘ swap` of every face
disc of `τ` is a disc of `o`: positivity tests the counter-clockwise disc itself. -/
theorem isPositive_mirror_iff {o : DiscOrientation S.carrier} (τ : S.DecoratedIdealTriangulation) :
    (mirror τ).IsPositive o ↔
      ∀ f, (τ.faceDisc f).comp ⟨Prod.swap, continuous_swap⟩ ∈ o.discs :=
  ⟨fun h f => faceDisc_mirror τ f ▸ h f, fun h f => (faceDisc_mirror τ f).symm ▸ h f⟩

/-- Reversing both the realization and the orientation keeps a d.i.t. positive: if `τ` is
positive for `o`, its mirror is positive for the reversed orientation `o.opposite`. -/
theorem isPositive_mirror_mirror {o : DiscOrientation S.carrier}
    {τ : S.DecoratedIdealTriangulation} (hτ : τ.IsPositive o) :
    (mirror τ).IsPositive o.opposite := fun f => by
  change ((mirror τ).faceDisc f).comp ⟨Prod.swap, continuous_swap⟩ ∈ o.discs
  rw [faceDisc_mirror τ f]
  exact hτ f

/-- Post-composing with a homeomorphism moves every edge by it. -/
theorem edge_smul (h : S.carrier ≃ₜ S.carrier) (τ : S.DecoratedIdealTriangulation)
    (e : τ.triangulation.1.Edge) : (h • τ).triangulation.2.edge e = h '' τ.triangulation.2.edge e :=
  Set.ext fun _ => ⟨fun ⟨x, hx, r⟩ => ⟨_, ⟨x, rfl, r⟩, hx⟩, fun ⟨_, ⟨x, rfl, r⟩, hz⟩ => ⟨x, hz, r⟩⟩

/-- `(a, b) ↦ (a, b⁻¹)`: the reflection of the punctured torus in its horizontal circle. -/
def flipY : torusPunctured.carrier ≃ₜ torusPunctured.carrier where
  toFun z := ⟨(z.1.1, z.1.2⁻¹), mem_carrier.2 fun e => mem_carrier.1 z.2
    (Prod.ext (Prod.mk.inj e).1 (inv_eq_one.1 (Prod.mk.inj e).2))⟩
  invFun z := ⟨(z.1.1, z.1.2⁻¹), mem_carrier.2 fun e => mem_carrier.1 z.2
    (Prod.ext (Prod.mk.inj e).1 (inv_eq_one.1 (Prod.mk.inj e).2))⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).inv) _
  continuous_invFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).inv) _

theorem flipY_flipY (z : torusPunctured.carrier) : flipY (flipY z) = z := flipY.left_inv z

theorem torusMap_snd_of (g : Fin 2) (y : stdSimplex ℝ (Fin 3)) (hy : y.1 2 = 0) :
    (torusMap ⟨g, y⟩).2 = 1 := by
  have := sum_three y
  fin_cases g
  · simp only [Fin.zero_eta, torusMap_apply, sq_zero, hy, ang_zero]
  · simp only [Fin.mk_one, torusMap_apply, sq_one, hy, sub_zero, ang_one]

theorem torusMap_fst_of (g : Fin 2) (y : stdSimplex ℝ (Fin 3)) (hy : y.1 0 = 0) :
    (torusMap ⟨g, y⟩).1 = 1 := by
  have := sum_three y
  fin_cases g
  · simp only [Fin.zero_eta, torusMap_apply, sq_zero]
    rw [show y.1 1 + y.1 2 = 1 by linarith, ang_one]
  · simp only [Fin.mk_one, torusMap_apply, sq_one, hy, ang_zero]

theorem torusMap_fst_eq_snd_of (g : Fin 2) (y : stdSimplex ℝ (Fin 3)) (hy : y.1 1 = 0) :
    (torusMap ⟨g, y⟩).1 = (torusMap ⟨g, y⟩).2 := by
  have := sum_three y
  fin_cases g
  · simp only [Fin.zero_eta, torusMap_apply, sq_zero, hy, zero_add]
  · simp only [Fin.mk_one, torusMap_apply, sq_one]
    rw [show y.1 0 = 1 - y.1 2 by linarith]

/-- The three edges of the witness are told apart by which coordinates equal `1`. -/
theorem mem_edge {a : Fin 3} {z : torusPunctured.carrier} (hz : z ∈ torusRealization.edge a) :
    (a = 0 → z.1.2 = 1) ∧ (a = 1 → z.1.1 = 1) ∧ (a = 2 → z.1.1 = z.1.2) := by
  obtain ⟨x, rfl, i, t, rfl, ht⟩ := hz
  have h := triangleEdge_apply_add_two i t
  rw [← ht] at h
  change (i = 0 → (torusMap ⟨x.1, x.2.1⟩).2 = 1) ∧ (i = 1 → (torusMap ⟨x.1, x.2.1⟩).1 = 1) ∧
    (i = 2 → (torusMap ⟨x.1, x.2.1⟩).1 = (torusMap ⟨x.1, x.2.1⟩).2)
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩ <;> subst hi
  · exact torusMap_snd_of _ _ h
  · exact torusMap_fst_of _ _ h
  · exact torusMap_fst_eq_snd_of _ _ h

theorem mem_edge_one_of {z : torusPunctured.carrier} (hz : z.1.1 = 1) :
    z ∈ torusRealization.edge 1 := by
  obtain ⟨s, hs, hb⟩ := exists_ang z.1.2
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact mem_carrier.1 z.2 (Prod.ext hz (by rw [← hb, ang_zero]))
  have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  refine ⟨⟨0, triangleEdge 1 ⟨s, hs.1, hs.2.le⟩, fun j => ?_⟩, Subtype.ext ?_, 1, _, rfl, rfl⟩
  · fin_cases j <;> simp [triangleEdge] <;> intro h <;> linarith [hs.2]
  · change torusMap ⟨0, triangleEdge 1 ⟨s, hs.1, hs.2.le⟩⟩ = z.1
    rw [torusMap_apply, sq_zero]
    refine Prod.ext ?_ ?_ <;> simp [triangleEdge, hz, hb, ang_one]

theorem flipY_image_edge_zero : flipY '' torusRealization.edge 0 = torusRealization.edge 0 := by
  have hsub : flipY '' torusRealization.edge 0 ⊆ torusRealization.edge 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have e : flipY z = z := Subtype.ext (Prod.ext rfl (by
      change z.1.2⁻¹ = z.1.2; rw [(mem_edge hz).1 rfl, inv_one]))
    rwa [e]
  exact Subset.antisymm hsub fun z hz => ⟨flipY z, hsub ⟨z, hz, rfl⟩, flipY_flipY z⟩

theorem flipY_image_edge_one : flipY '' torusRealization.edge 1 = torusRealization.edge 1 := by
  have hsub : flipY '' torusRealization.edge 1 ⊆ torusRealization.edge 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_edge_one_of ((mem_edge hz).2.1 rfl)
  exact Subset.antisymm hsub fun z hz => ⟨flipY z, hsub ⟨z, hz, rfl⟩, flipY_flipY z⟩

theorem ang_ne_one {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ang s ≠ 1 := fun h => by
  rcases (ang_eq_one_iff ⟨h0.le, h1.le⟩).1 h with h | h <;> linarith

/-- A point of the anti-diagonal: `(ang (1/4), ang (1/4)⁻¹)`, the image of a point of `e`. -/
def antiDiagonalPoint : torusPunctured.carrier :=
  flipY (torusRealization.toFun ⟨0, triangleEdge 2 ⟨3 / 4, by norm_num, by norm_num⟩, fun j => by
    fin_cases j <;> simp [triangleEdge]; norm_num⟩)

theorem antiDiagonalPoint_val : antiDiagonalPoint.1 = (ang (1 / 4), (ang (1 / 4))⁻¹) := by
  simp only [antiDiagonalPoint, flipY, torusRealization, realMap, incl,
    Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, ContinuousMap.coe_mk, Sigma.map, id,
    torusMap_apply, sq_zero]
  simp [triangleEdge]
  norm_num

/-- Fig. 3 before the move: the witness cut along its diagonal `e`, decorated by `![0, 2]`, so
`e = 1^0 = 2^1` and both stars sit at `(0, 0)`. -/
def torusFig3 : torusPunctured.DecoratedIdealTriangulation := ⟨torusIdealTriangulation, ![0, 2]⟩

/-- Fig. 3 after the move: the torus cut along the other diagonal, the mirror of the witness moved
by `flipY`, so again counter-clockwise. Face `0` is `(0,1), (1,0), (1,1)` with its star at `(1,0)`
(`y'`), face `1` is `(1,0), (0,1), (0,0)` with its star at `(0,0)` (`x'`). -/
def torusFig3' : torusPunctured.DecoratedIdealTriangulation :=
  flipY • (⟨⟨mirrorΔ torusΔ, mirrorRealization torusRealization⟩, ![1, 2]⟩ :
    torusPunctured.DecoratedIdealTriangulation)

theorem arcSet_torusFig3' (f : Fin 2) (k : Fin 3) :
    torusFig3'.arcSet f k = flipY '' torusRealization.edge (torusFig3'.arc f k) := by
  unfold arcSet torusFig3'
  rw [edge_smul]
  exact congrArg _ (edge_mirrorRealization _ _)

/-- Kashaev's decorated move (Fig. 3) along the diagonal of the once-punctured torus. -/
theorem isDecoratedFlip_torusFig3 :
    torusFig3.IsDecoratedFlip torusFig3' (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) := by
  have hne : ∀ f : Fin 2, ¬ (f ≠ 0 ∧ f ≠ 1) := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have cover : ∀ (τ : torusPunctured.DecoratedIdealTriangulation) (a b : τ.triangulation.1.Face),
      (∀ f, f = a ∨ f = b) → range (τ.decoratedFace a) ∪ range (τ.decoratedFace b) = univ := by
    intro τ a b hab
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨f, w⟩, hw⟩ := τ.triangulation.2.isQuotientMap.surjective z
    have e : τ.decoratedFace f ⟨⟨fun k => w.1.1 (k + τ.corner f), fun _ => w.1.2.1 _,
        (Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl).trans w.1.2.2⟩,
        fun k => w.2 (k + τ.corner f)⟩ = z := by
      rw [← hw]
      unfold decoratedFace
      congr 2
      refine Subtype.ext (Subtype.ext (funext fun j => ?_))
      simp
    rcases hab f with rfl | rfl
    exacts [Or.inl ⟨_, e⟩, Or.inr ⟨_, e⟩]
  have inv1 : ∀ s : ℝ, (ang (1 - s))⁻¹ = ang s := fun s =>
    (eq_inv_of_mul_eq_one_left (by rw [← ang_add, show s + (1 - s) = 1 by ring, ang_one])).symm
  have v0 : ∀ p : ↥idealTriangle,
      (torusFig3.decoratedFace (0 : Fin 2) p).1 = (ang (p.1.1 1 + p.1.1 2), ang (p.1.1 2)) := by
    intro p
    show torusMap ⟨(0 : Fin 2), ⟨fun j => p.1.1 (j - 0), _⟩⟩ = _
    rw [torusMap_apply, sq_zero]
    rfl
  have v1' : ∀ q : ↥idealTriangle,
      (torusFig3'.decoratedFace (1 : Fin 2) q).1 = (ang (q.1.1 1), (ang (1 - q.1.1 2))⁻¹) := by
    intro q
    show ((torusMap ⟨(1 : Fin 2), ⟨fun j => q.1.1 (-j - 2), _⟩⟩).1,
      (torusMap ⟨(1 : Fin 2), ⟨fun j => q.1.1 (-j - 2), _⟩⟩).2⁻¹) = _
    rw [torusMap_apply, sq_one]
    rfl
  have v0' : ∀ q : ↥idealTriangle,
      (torusFig3'.decoratedFace (0 : Fin 2) q).1 =
        (ang (q.1.1 1 + q.1.1 0), (ang (q.1.1 0))⁻¹) := by
    intro q
    show ((torusMap ⟨(0 : Fin 2), ⟨fun j => q.1.1 (-j - 1), _⟩⟩).1,
      (torusMap ⟨(0 : Fin 2), ⟨fun j => q.1.1 (-j - 1), _⟩⟩).2⁻¹) = _
    rw [torusMap_apply, sq_zero]
    rfl
  have mk : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → a ≠ 1 → b ≠ 1 → c ≠ 1 →
      ∃ p : ↥idealTriangle, p.1.1 0 = a ∧ p.1.1 1 = b ∧ p.1.1 2 = c :=
    fun a b c ha hb hc hs h0 h1 h2 => ⟨⟨mk3 a b c ha hb hc hs, fun j => by
      fin_cases j <;> simpa [mk3]⟩, by simp [mk3]⟩
  have bd : ∀ p : ↥idealTriangle, p.1.1 0 + p.1.1 1 + p.1.1 2 = 1 ∧ (∀ j, 0 ≤ p.1.1 j) ∧
      ∀ j, p.1.1 j < 1 := fun p =>
    ⟨sum_three p.1, fun j => p.1.2.1 j, fun j => lt_of_le_of_ne (by
      have := sum_three p.1; have := p.1.2.1 0; have := p.1.2.1 1; have := p.1.2.1 2
      fin_cases j <;> simp <;> linarith) (p.2 j)⟩
  refine ⟨h01, h01.symm, by decide, by decide, fun a he => ?_, ?_, ?_, ?_, ?_,
    ⟨⟨fun f => (hne f.1 f.2).elim, fun f => (hne f.1 ⟨f.2.2, f.2.1⟩).elim,
      fun f => (hne f.1 f.2).elim, fun f => (hne f.1 ⟨f.2.2, f.2.1⟩).elim⟩,
      fun f => (hne f.1 f.2).elim⟩, ?_, ?_, ?_⟩
  · have hp : antiDiagonalPoint ∈ torusFig3'.arcSet (1 : Fin 2) 0 := by
      rw [arcSet_torusFig3', show torusFig3'.arc (1 : Fin 2) 0 = (2 : Fin 3) from rfl]
      exact ⟨_, ⟨_, rfl, 2, _, rfl, rfl⟩, rfl⟩
    rw [← he] at hp
    obtain ⟨h0, h1, h2⟩ := mem_edge (a := a) hp
    have hq : ang (1 / 4) ≠ 1 := ang_ne_one (by norm_num) (by norm_num)
    rw [antiDiagonalPoint_val] at h0 h1 h2
    fin_cases a
    · exact hq (inv_eq_one.1 (h0 rfl))
    · exact hq (h1 rfl)
    · have e : ang (1 / 4) * ang (1 / 4) = ang (1 / 2) := by rw [← ang_add]; norm_num
      exact ang_ne_one (s := 1 / 2) (by norm_num) (by norm_num)
        (e ▸ mul_eq_one_iff_eq_inv.2 (h2 rfl))
  · rw [arcSet_torusFig3', show torusFig3'.arc (1 : Fin 2) 1 = (1 : Fin 3) from rfl]
    exact flipY_image_edge_one
  · rw [arcSet_torusFig3', show torusFig3'.arc (1 : Fin 2) 2 = (0 : Fin 3) from rfl]
    exact flipY_image_edge_zero
  · rw [arcSet_torusFig3', show torusFig3'.arc (0 : Fin 2) 0 = (0 : Fin 3) from rfl]
    exact flipY_image_edge_zero
  · rw [arcSet_torusFig3', show torusFig3'.arc (0 : Fin 2) 2 = (1 : Fin 3) from rfl]
    exact flipY_image_edge_one
  · exact (cover torusFig3' (1 : Fin 2) (0 : Fin 2)
      (show ∀ f : Fin 2, f = 1 ∨ f = 0 by decide)).trans
      (cover torusFig3 (0 : Fin 2) (1 : Fin 2) (show ∀ f : Fin 2, f = 0 ∨ f = 1 by decide)).symm
  · intro ε hε
    refine ⟨min (ε / 2) (1 / 2), ⟨by positivity,
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun p hp => ?_⟩
    obtain ⟨hs, hn, hl⟩ := bd p
    have h1 := min_le_left (ε / 2) (1 / 2)
    have h2 := min_le_right (ε / 2) (1 / 2)
    have := hn 0; have := hn 1; have := hn 2; have := hl 0; have := hl 2
    obtain ⟨q, e0, e1, e2⟩ := mk (p.1.1 0 - p.1.1 2) (p.1.1 1 + p.1.1 2) (p.1.1 2)
      (by linarith) (by linarith) (hn 2) (by linarith) (by linarith) (by linarith) (hl 2).ne
    refine ⟨q, by rw [e0]; linarith, Subtype.ext ?_⟩
    rw [v1', v0, e1, e2, inv1]
  · intro ε hε
    refine ⟨min (ε / 2) (1 / 2), ⟨by positivity,
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun q hq => ?_⟩
    obtain ⟨hs, hn, hl⟩ := bd q
    have h1 := min_le_left (ε / 2) (1 / 2)
    have h2 := min_le_right (ε / 2) (1 / 2)
    have := hn 0; have := hn 1; have := hn 2; have := hl 0
    obtain ⟨p, e0, e1, e2⟩ := mk (q.1.1 2) (q.1.1 0 - q.1.1 2) (q.1.1 1 + q.1.1 2)
      (hn 2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨p, by rw [e1]; linarith, Subtype.ext ?_⟩
    rw [v0', v0, e1, e2, show q.1.1 1 + q.1.1 2 = 1 - q.1.1 0 by linarith, ← inv1 (q.1.1 0),
      inv_inv]
    exact Prod.ext (congrArg ang (by linarith)) rfl

def torusDecorated : torusPunctured.DecoratedIdealTriangulation :=
  ⟨torusIdealTriangulation, fun _ => 0⟩

/-- The midpoint `(1/2, 1/2, 0)` of the side `0` of the ideal triangle. -/
def sideMidpoint : ↥idealTriangle :=
  ⟨mk3 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num), fun j => by
    fin_cases j <;> simp [mk3]⟩

/-- Every d.i.t. is isotopic to itself. -/
theorem isIsotopic_refl (τ : S.DecoratedIdealTriangulation) : IsIsotopic τ τ :=
  ⟨1, Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _), Equiv.refl _,
    fun _ => ⟨Homeomorph.refl _, fun _ _ => Iff.rfl, rfl⟩⟩

/-- Isotopy of d.i.t.s is symmetric: invert the homeomorphism, the relabelling and the
reparametrisations. -/
theorem isIsotopic_symm {τ τ' : S.DecoratedIdealTriangulation} (h : IsIsotopic τ τ') :
    IsIsotopic τ' τ := by
  obtain ⟨g, hg, ν, hν⟩ := h
  refine ⟨g⁻¹, Homeomorph.IsotopicThrough.inv_one hg, ν.symm, fun f => ?_⟩
  obtain ⟨φ, hφ, e⟩ := hν (ν.symm f)
  rw [Equiv.apply_symm_apply] at e
  refine ⟨φ.symm, fun x j => ?_, ?_⟩
  · have := (hφ (φ.symm x) j).symm
    rwa [φ.apply_symm_apply] at this
  · funext x
    have := congrFun e (φ.symm x)
    simp only [Function.comp_apply, φ.apply_symm_apply] at this
    simp only [Function.comp_apply, this, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]

/-- Isotopy of d.i.t.s is transitive: compose the homeomorphisms, the relabellings and the
reparametrisations. -/
theorem isIsotopic_trans {τ τ' τ'' : S.DecoratedIdealTriangulation} (h₁ : IsIsotopic τ τ')
    (h₂ : IsIsotopic τ' τ'') : IsIsotopic τ τ'' := by
  obtain ⟨g, hg, ν, hν⟩ := h₁
  obtain ⟨g', hg', ν', hν'⟩ := h₂
  refine ⟨g' * g, Homeomorph.IsotopicThrough.mul_one hg' hg, ν.trans ν', fun f => ?_⟩
  obtain ⟨φ, hφ, e⟩ := hν f
  obtain ⟨φ', hφ', e'⟩ := hν' (ν f)
  refine ⟨φ'.trans φ, fun x j => (hφ (φ' x) j).trans (hφ' x j), ?_⟩
  funext x
  have h1 := congrFun e' x
  have h2 := congrFun e (φ' x)
  simp only [Function.comp_apply] at h1 h2 ⊢
  rw [Equiv.trans_apply, h1, h2]
  rfl

/-- Two d.i.t.s of `(S, o)` with the same class in `Δ̃_Σ` are isotopic (`IsIsotopic` is already an
equivalence relation, so the quotient identifies nothing more). -/
theorem isIsotopic_of_mk_eq {o : DiscOrientation S.carrier}
    {τ τ' : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}}
    (h : (Quot.mk _ τ : S.DecoratedTriangulations o) = Quot.mk _ τ') : IsIsotopic τ.1 τ'.1 := by
  have hr := Quot.eqvGen_exact
    (r := fun τ τ' : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o} =>
      IsIsotopic τ.1 τ'.1) h
  clear h
  induction hr with
  | rel _ _ r => exact r
  | refl _ => exact isIsotopic_refl _
  | symm _ _ _ ih => exact isIsotopic_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact isIsotopic_trans ih₁ ih₂

/-- Two triangles with the same class up to isotopy are the same triangle up to isotopy. -/
theorem sameTriangle_of_eqvGen {o : DiscOrientation S.carrier}
    (refl' : ∀ p, S.SameTriangle o p p) {p q}
    (h : Relation.EqvGen (S.SameTriangle o) p q) : S.SameTriangle o p q := by
  induction h with
  | rel _ _ r => exact r
  | refl p => exact refl' p
  | symm _ _ _ ih =>
    obtain ⟨g, hg, ν, hν, e⟩ := ih
    refine ⟨g⁻¹, Homeomorph.IsotopicThrough.inv_one hg, ν.symm, fun f => ?_,
      ν.symm_apply_eq.2 e.symm⟩
    obtain ⟨φ, hφ, e'⟩ := hν (ν.symm f)
    rw [Equiv.apply_symm_apply] at e'
    refine ⟨φ.symm, fun x j => ?_, ?_⟩
    · have := (hφ (φ.symm x) j).symm
      rwa [φ.apply_symm_apply] at this
    · funext x
      have := congrFun e' (φ.symm x)
      simp only [Function.comp_apply, φ.apply_symm_apply] at this
      simp only [Function.comp_apply, this, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨g, hg, ν, hν, e⟩ := ih₁
    obtain ⟨g', hg', ν', hν', e'⟩ := ih₂
    refine ⟨g' * g, Homeomorph.IsotopicThrough.mul_one hg' hg, ν.trans ν', fun f => ?_,
      by rw [Equiv.trans_apply, e, e']⟩
    obtain ⟨φ, hφ, d⟩ := hν f
    obtain ⟨φ', hφ', d'⟩ := hν' (ν f)
    refine ⟨φ'.trans φ, fun x j => (hφ (φ' x) j).trans (hφ' x j), ?_⟩
    funext x
    have h1 := congrFun d' x
    have h2 := congrFun d (φ' x)
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [Equiv.trans_apply, h1, h2]
    rfl

/-- Every triangle of the class of `τ` is one of the triangles of `τ`. -/
theorem classFace_surjective {o : DiscOrientation S.carrier}
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}) :
    Function.Surjective (classFace τ) := by
  rintro ⟨t, ht⟩
  induction t using Quot.inductionOn with
  | h p =>
    obtain ⟨h, hh, ν, hν⟩ := isIsotopic_of_mk_eq ht
    exact ⟨ν p.2, Subtype.ext (Quot.sound ⟨h, hh, ν, hν, rfl⟩).symm⟩

/-- Catalogue: qt-con-the-induced-action-of-m-sigma-on-delta-sigma-and-the-morphis. -/
theorem homeomorphAction_mk_ne {o : DiscOrientation S.carrier} (g : o.orientationPreserving)
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o})
    (hg : ¬ IsIsotopic τ.1 (g.1 • τ.1)) :
    homeomorphAction o g (Quot.mk _ τ) ≠ Quot.mk _ τ := by
  obtain ⟨hp, e⟩ := mappingClassAction_mk g τ
  intro h
  exact hg (isIsotopic_of_mk_eq (e.symm.trans h).symm)

/-- Catalogue: qt-con-the-induced-action-of-m-sigma-on-delta-sigma-and-the-morphis. -/
theorem mappingClassAction_mk_ne {o : DiscOrientation S.carrier} (g : o.orientationPreserving)
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o})
    (hg : ¬ IsIsotopic τ.1 (g.1 • τ.1)) :
    mappingClassAction o (QuotientGroup.mk g) (Quot.mk _ τ) ≠ Quot.mk _ τ := by
  obtain ⟨hp, e⟩ := mappingClassAction_mk g τ
  rw [e]
  exact fun h => hg (isIsotopic_of_mk_eq h.symm)

/-- The mapping class `[g]` of an orientation-preserving `g` with `g • τ` not isotopic to `τ` is not
the unit of `M_Σ`: it acts non-trivially on `Δ̃_Σ`. This rules out the one-point group. Catalogue:
qt-con-the-induced-action-of-m-sigma-on-delta-sigma-and-the-morphis. -/
theorem mappingClassGroup_mk_ne_one {o : DiscOrientation S.carrier} (g : o.orientationPreserving)
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o})
    (hg : ¬ IsIsotopic τ.1 (g.1 • τ.1)) :
    (QuotientGroup.mk g : o.orientationPreserving ⧸
      Homeomorph.isotopicToOne o.orientationPreserving) ≠ 1 := fun h =>
  mappingClassAction_mk_ne g τ hg (by rw [h, map_one]; rfl)

/-- The elliptic involution `(a, b) ↦ (a⁻¹, b⁻¹)` of the punctured torus. -/
def ellipticInvolution : torusPunctured.carrier ≃ₜ torusPunctured.carrier where
  toFun z := ⟨(z.1.1⁻¹, z.1.2⁻¹), mem_carrier.2 fun e => mem_carrier.1 z.2
    (Prod.ext (inv_eq_one.1 (Prod.mk.inj e).1) (inv_eq_one.1 (Prod.mk.inj e).2))⟩
  invFun z := ⟨(z.1.1⁻¹, z.1.2⁻¹), mem_carrier.2 fun e => mem_carrier.1 z.2
    (Prod.ext (inv_eq_one.1 (Prod.mk.inj e).1) (inv_eq_one.1 (Prod.mk.inj e).2))⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  continuous_toFun := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).inv.prodMk
      (continuous_snd.comp continuous_subtype_val).inv) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).inv.prodMk
      (continuous_snd.comp continuous_subtype_val).inv) _

/-- The elliptic involution is an involution. -/
theorem ellipticInvolution_twice (z : torusPunctured.carrier) :
    ellipticInvolution (ellipticInvolution z) = z := ellipticInvolution.left_inv z

/-- A point of the torus with second coordinate `1` lies on the edge `0`. -/
theorem mem_edge_zero_of {z : torusPunctured.carrier} (hz : z.1.2 = 1) :
    z ∈ torusRealization.edge 0 := by
  obtain ⟨s, hs, ha⟩ := exists_ang z.1.1
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact mem_carrier.1 z.2 (Prod.ext (by rw [← ha, ang_zero]) hz)
  have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  refine ⟨⟨0, triangleEdge 0 ⟨s, hs.1, hs.2.le⟩, fun j => ?_⟩, Subtype.ext ?_, 0, _, rfl, rfl⟩
  · fin_cases j <;> simp [triangleEdge] <;> intro h <;> linarith [hs.2]
  · change torusMap ⟨0, triangleEdge 0 ⟨s, hs.1, hs.2.le⟩⟩ = z.1
    rw [torusMap_apply, sq_zero]
    refine Prod.ext ?_ ?_ <;> simp [triangleEdge, hz, ha, ang_zero]

/-- The elliptic involution maps the edge `0` onto itself. -/
theorem ellipticInvolution_image_edge_zero :
    ellipticInvolution '' torusRealization.edge 0 = torusRealization.edge 0 := by
  have hsub : ellipticInvolution '' torusRealization.edge 0 ⊆ torusRealization.edge 0 := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_edge_zero_of ?_
    change z.1.2⁻¹ = 1
    rw [(mem_edge hz).1 rfl, inv_one]
  exact Subset.antisymm hsub fun z hz =>
    ⟨ellipticInvolution z, hsub ⟨z, hz, rfl⟩, ellipticInvolution_twice z⟩

/-- The elliptic involution maps the edge `1` onto itself. -/
theorem ellipticInvolution_image_edge_one :
    ellipticInvolution '' torusRealization.edge 1 = torusRealization.edge 1 := by
  have hsub : ellipticInvolution '' torusRealization.edge 1 ⊆ torusRealization.edge 1 := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_edge_one_of ?_
    change z.1.1⁻¹ = 1
    rw [(mem_edge hz).2.1 rfl, inv_one]
  exact Subset.antisymm hsub fun z hz =>
    ⟨ellipticInvolution z, hsub ⟨z, hz, rfl⟩, ellipticInvolution_twice z⟩

/-- The arcs of the elliptic image of `torusFig3'` are the images of its arcs. -/
theorem arcSet_ellipticInvolution_torusFig3' (f : Fin 2) (k : Fin 3) :
    (ellipticInvolution • torusFig3').arcSet f k =
      ellipticInvolution '' (flipY '' torusRealization.edge (torusFig3'.arc f k)) := by
  unfold arcSet
  rw [edge_smul]
  exact congrArg (ellipticInvolution '' ·) (arcSet_torusFig3' f k)

/-- The first face of `torusFig3` in the coordinates of the torus. -/
theorem torusFig3_decoratedFace_zero_val (p : ↥idealTriangle) :
    (torusFig3.decoratedFace (0 : Fin 2) p).1 = (ang (p.1.1 1 + p.1.1 2), ang (p.1.1 2)) := by
  show torusMap ⟨(0 : Fin 2), ⟨fun j => p.1.1 (j - 0), _⟩⟩ = _
  rw [torusMap_apply, sq_zero]
  rfl

/-- The face `x'` of `torusFig3'` in the coordinates of the torus. -/
theorem torusFig3'_decoratedFace_one_val (q : ↥idealTriangle) :
    (torusFig3'.decoratedFace (1 : Fin 2) q).1 = (ang (q.1.1 1), (ang (1 - q.1.1 2))⁻¹) := by
  show ((torusMap ⟨(1 : Fin 2), ⟨fun j => q.1.1 (-j - 2), _⟩⟩).1,
    (torusMap ⟨(1 : Fin 2), ⟨fun j => q.1.1 (-j - 2), _⟩⟩).2⁻¹) = _
  rw [torusMap_apply, sq_one]
  rfl

/-- A point of the ideal triangle with prescribed coordinates. -/
theorem exists_idealTriangle_coords (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (h0 : a ≠ 1) (h1 : b ≠ 1) (h2 : c ≠ 1) :
    ∃ p : ↥idealTriangle, p.1.1 0 = a ∧ p.1.1 1 = b ∧ p.1.1 2 = c :=
  ⟨⟨mk3 a b c ha hb hc hs, fun j => by fin_cases j <;> simpa [mk3]⟩, by simp [mk3]⟩

/-- The elliptic image of Kashaev's move on the torus, which has the arcs of the move and the
empty relabelling of the other triangles, is not a move: its `x'` is starred at the corner
opposite `0_x` at the puncture, so the triangle `x` near `0_x` (the point
`(1 - 3s, 2s, s)`) does not lie in `x'` near its star (its first coordinate would be
`ang (3s + q₁) = 1` with `0 < 3s + q₁ < 1`).
Catalogue: qt-def-decorated-elementary-move-along-an-ideal-arc. -/
theorem not_isDecoratedFlip_ellipticInvolution_torusFig3 :
    ¬ torusFig3.IsDecoratedFlip (ellipticInvolution • torusFig3') (0 : Fin 2) (1 : Fin 2)
      (1 : Fin 2) (0 : Fin 2) := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, hx, -⟩
  obtain ⟨δ, ⟨hδ, -⟩, h⟩ := hx (1 / 2) (by norm_num)
  have hm := min_le_right δ (1 / 2)
  have hm' := min_le_left δ (1 / 2)
  have hpos : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  obtain ⟨p, e0, e1, e2⟩ := exists_idealTriangle_coords (1 - 3 * (min δ (1 / 2) / 6))
    (2 * (min δ (1 / 2) / 6)) (min δ (1 / 2) / 6) (by linarith) (by linarith) (by linarith)
    (by ring) (by linarith) (by linarith) (by linarith)
  obtain ⟨q, hq, e⟩ := h p (by rw [e0]; linarith)
  have hs := sum_three q.1
  have := q.1.2.1 0; have := q.1.2.1 1; have := q.1.2.1 2
  have ef : ((torusFig3'.decoratedFace (1 : Fin 2) q).1.1)⁻¹ =
      (torusFig3.decoratedFace (0 : Fin 2) p).1.1 :=
    congrArg (fun z : torusPunctured.carrier => z.1.1) e
  rw [torusFig3'_decoratedFace_one_val, torusFig3_decoratedFace_zero_val] at ef
  dsimp only at ef
  rw [e1, e2] at ef
  have h3 : ang (2 * (min δ (1 / 2) / 6) + min δ (1 / 2) / 6 + q.1.1 1) = 1 := by
    rw [ang_add, ← ef, inv_mul_cancel]
  exact ang_ne_one (by linarith) (by linarith) h3

/-- The elliptic image of Kashaev's move on the torus has the outer arcs of Fig. 3:
`1^{x'} = 1^y`, `2^{x'} = 2^x`, `0^{y'} = 0^y`, `2^{y'} = 0^x`, as the move itself has.
Catalogue: qt-def-decorated-elementary-move-along-an-ideal-arc. -/
theorem ellipticInvolution_torusFig3'_outer_arcs :
    (ellipticInvolution • torusFig3').arcSet (1 : Fin 2) 1 = torusFig3.arcSet (1 : Fin 2) 1 ∧
      (ellipticInvolution • torusFig3').arcSet (1 : Fin 2) 2 = torusFig3.arcSet (0 : Fin 2) 2 ∧
      (ellipticInvolution • torusFig3').arcSet (0 : Fin 2) 0 = torusFig3.arcSet (1 : Fin 2) 0 ∧
      (ellipticInvolution • torusFig3').arcSet (0 : Fin 2) 2 = torusFig3.arcSet (0 : Fin 2) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arcSet_ellipticInvolution_torusFig3',
      show torusFig3'.arc (1 : Fin 2) 1 = (1 : Fin 3) from rfl, flipY_image_edge_one]
    exact ellipticInvolution_image_edge_one
  · rw [arcSet_ellipticInvolution_torusFig3',
      show torusFig3'.arc (1 : Fin 2) 2 = (0 : Fin 3) from rfl, flipY_image_edge_zero]
    exact ellipticInvolution_image_edge_zero
  · rw [arcSet_ellipticInvolution_torusFig3',
      show torusFig3'.arc (0 : Fin 2) 0 = (0 : Fin 3) from rfl, flipY_image_edge_zero]
    exact ellipticInvolution_image_edge_zero
  · rw [arcSet_ellipticInvolution_torusFig3',
      show torusFig3'.arc (0 : Fin 2) 2 = (1 : Fin 3) from rfl, flipY_image_edge_one]
    exact ellipticInvolution_image_edge_one

/-- Kashaev's move on the torus is a move and its elliptic image is not, although the two have
the same outer arcs: the move is told by its stars.
Catalogue: qt-def-decorated-elementary-move-along-an-ideal-arc. -/
theorem isDecoratedFlip_torusFig3_not_ellipticInvolution :
    torusFig3.IsDecoratedFlip torusFig3' (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) ∧
      ¬ torusFig3.IsDecoratedFlip (ellipticInvolution • torusFig3') (0 : Fin 2) (1 : Fin 2)
        (1 : Fin 2) (0 : Fin 2) :=
  ⟨isDecoratedFlip_torusFig3, not_isDecoratedFlip_ellipticInvolution_torusFig3⟩

/-- The set `τ̇` remembers the decoration: two d.i.t.s on one ideal triangulation with the same
decorated triangles have the same distinguished corners. -/
theorem corner_eq_of_triangles_eq {T : S.IdealTriangulation} {c c' : T.1.Face → Fin 3}
    (h : (⟨T, c⟩ : S.DecoratedIdealTriangulation).triangles =
      (⟨T, c'⟩ : S.DecoratedIdealTriangulation).triangles) : c = c' := by
  funext f
  obtain ⟨g, hg⟩ : (⟨T, c⟩ : S.DecoratedIdealTriangulation).decoratedFace f ∈
      (⟨T, c'⟩ : S.DecoratedIdealTriangulation).triangles := h ▸ ⟨f, rfl⟩
  obtain ⟨rfl, e⟩ := eq_of_decoratedFace_pt (congrFun hg pt)
  exact e.symm

/-- An ideal triangulation with `n` triangles carries `3 ^ n` decorations: one of three corners
for each triangle, chosen independently. -/
theorem card_decorations (T : S.IdealTriangulation) :
    Nat.card {τ : S.DecoratedIdealTriangulation // τ.triangulation = T} =
      3 ^ Nat.card T.1.Face := by
  have e : {τ : S.DecoratedIdealTriangulation // τ.triangulation = T} ≃ (T.1.Face → Fin 3) :=
    { toFun := fun τ => τ.2 ▸ τ.1.corner
      invFun := fun c => ⟨⟨T, c⟩, rfl⟩
      left_inv := by rintro ⟨⟨T', c⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem faceDisc_torusDecorated_injective (f : Fin 2) :
    Function.Injective (torusDecorated.faceDisc f) := by
  intro p q h
  have h' : torusMap ⟨f, (idealTriangleDisc p).1⟩ = torusMap ⟨f, (idealTriangleDisc q).1⟩ :=
    congrArg Subtype.val h
  have e := eq_of_torusMap_eq (idealTriangleDisc p).2 (idealTriangleDisc q).2 h'
  have e1 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 1) e
  have e2 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 2) e
  simp [idealTriangleDisc] at e1 e2
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

/-- The two triangles of the punctured torus are positive for its counterclockwise orientation:
the disc of each face, which runs from `v₀` towards `v₁` and `v₂`, winds once counterclockwise. -/
theorem isPositive_torusDecorated : torusDecorated.IsPositive TorusTriangulation.orientation := by
  intro f
  fin_cases f
  · refine mem_orientation_of_shear _ (faceDisc_torusDecorated_injective 0) (1 / 2) (1 / 4)
      (1 / 4) (by norm_num) (fun p => ?_) fun p => ?_
    · change ang (sq 0 (idealTriangleDisc p).1).1 = _
      congr 1
      simp [sq_zero, idealTriangleDisc]
      ring
    · change ang (sq 0 (idealTriangleDisc p).1).2 = _
      congr 1
      simp [sq_zero, idealTriangleDisc]
      ring
  · refine mem_orientation_of_shear _ (faceDisc_torusDecorated_injective 1) (1 / 2) (3 / 4)
      (-(1 / 4)) (by norm_num) (fun p => ?_) fun p => ?_
    · change ang (sq 1 (idealTriangleDisc p).1).1 = _
      congr 1
      simp [sq_one, idealTriangleDisc]
      ring
    · change ang (sq 1 (idealTriangleDisc p).1).2 = _
      congr 1
      simp [sq_one, idealTriangleDisc]
      ring

/-- The Dehn twist keeps the counterclockwise orientation of the punctured torus. -/
theorem twist_mem_orientationPreserving :
    twist ∈ TorusTriangulation.orientation.orientationPreserving :=
  fun φ => comp_mem_orientation_iff_of_shear twist (fun _ => rfl) φ

/-- An example of the action. On the punctured torus with its counterclockwise orientation the
mapping class of the Dehn twist carries the class of the two triangles to the class of the
twisted triangles, which are positive again. -/
theorem mappingClassAction_twist :
    ∃ hp : (twist • torusDecorated).IsPositive TorusTriangulation.orientation,
      mappingClassAction TorusTriangulation.orientation
          (QuotientGroup.mk ⟨twist, twist_mem_orientationPreserving⟩)
          (Quot.mk _ ⟨torusDecorated, isPositive_torusDecorated⟩) =
        Quot.mk _ ⟨twist • torusDecorated, hp⟩ :=
  mappingClassAction_mk ⟨twist, twist_mem_orientationPreserving⟩
    ⟨torusDecorated, isPositive_torusDecorated⟩

/-- The decorated triangles of the witness are its two faces: every distinguished corner is
`v₀`. -/
theorem decoratedFace_torusDecorated (f : Fin 2) (x : ↥idealTriangle) :
    torusDecorated.decoratedFace f x = torusRealization.toFun ⟨f, x⟩ := by
  refine congrArg torusRealization.toFun (Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext ?_))))
  funext j
  change x.1.1 (j - 0) = x.1.1 j
  rw [sub_zero]

/-- Isotopy sees the Dehn twist. On the punctured torus the two triangles and their images under
the Dehn twist are not isotopic, however the faces are matched: a loop that crosses the edges
`b = 1` and `a = b` once each makes no turn in the first coordinate, a homeomorphism isotopic to
the identity keeps that number, and the twist makes it one turn. -/
theorem not_isIsotopic_twist_torusDecorated :
    ¬ IsIsotopic torusDecorated (twist • torusDecorated) := by
  rintro ⟨h, hh, ν, hν⟩
  refine not_exists_twist_eq
    ⟨h, Subgroup.subset_normalClosure (isotopicThrough_top_iff.1 hh), ν, fun f => ?_⟩
  obtain ⟨φ, hφ, e⟩ := hν f
  refine ⟨φ, hφ, fun x => ?_⟩
  have q : twist (torusDecorated.decoratedFace (ν f) x) =
      h (torusDecorated.decoratedFace f (φ x)) := congrFun e x
  exact (congrArg twist (decoratedFace_torusDecorated (ν f) x)).symm.trans
    (q.trans (congrArg h (decoratedFace_torusDecorated f (φ x))))

/-- The action is not trivial, and isotopy classes are finer than combinatorial types: on the
punctured torus the mapping class of the Dehn twist moves the class of the two triangles. -/
theorem mappingClassAction_twist_ne :
    mappingClassAction TorusTriangulation.orientation
        (QuotientGroup.mk ⟨twist, twist_mem_orientationPreserving⟩)
        (Quot.mk _ ⟨torusDecorated, isPositive_torusDecorated⟩) ≠
      Quot.mk _ ⟨torusDecorated, isPositive_torusDecorated⟩ :=
  mappingClassAction_mk_ne ⟨twist, twist_mem_orientationPreserving⟩
    ⟨torusDecorated, isPositive_torusDecorated⟩ not_isIsotopic_twist_torusDecorated

/-- The mapping class of the Dehn twist of the punctured torus is not the unit of `M_Σ`. -/
theorem mappingClass_twist_ne_one :
    (QuotientGroup.mk ⟨twist, twist_mem_orientationPreserving⟩ :
      TorusTriangulation.orientation.orientationPreserving ⧸
        Homeomorph.isotopicToOne TorusTriangulation.orientation.orientationPreserving) ≠ 1 :=
  mappingClassGroup_mk_ne_one ⟨twist, twist_mem_orientationPreserving⟩
    ⟨torusDecorated, isPositive_torusDecorated⟩ not_isIsotopic_twist_torusDecorated

/-- The segment from the middle `(0, 1/2, 1/2)`
of the side opposite `v₀` to the middle `(1/2, 1/2, 0)` of the side opposite `v₂`. -/
def segment02 : C(I, ↥idealTriangle) where
  toFun s := ⟨mk3 (s / 2) (1 / 2) ((1 - s) / 2) (by linarith [s.2.1]) (by norm_num)
    (by linarith [s.2.2]) (by ring), fun j => by
      have := s.2.1; have := s.2.2
      fin_cases j <;> simp [mk3] <;> intro h <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    fin_cases j
    · exact continuous_subtype_val.div_const 2
    · exact continuous_const
    · exact (continuous_const.sub continuous_subtype_val).div_const 2

/-- The reversed segment `segment02`. -/
def segment20 : C(I, ↥idealTriangle) := segment02.comp ⟨σ, continuous_symm⟩

/-- The two triangles of the punctured torus are different up to isotopy: no homeomorphism
isotopic to the identity carries the two triangles onto each other, sides onto sides. The first
coordinate makes one turn backwards along the loop that crosses the edges `a = 1` and `b = 1` once
each inside the two faces, and one turn forwards along the loop with the faces exchanged. -/
theorem isCarriedBy_torusDecorated_eq_self {h : torusPunctured.carrier ≃ₜ torusPunctured.carrier}
    (hh : Homeomorph.IsotopicThrough ⊤ h 1) {ν : Fin 2 ≃ Fin 2}
    (H : torusDecorated.IsCarriedBy torusDecorated h ν) (f : Fin 2) : ν f = f := by
  have two : ∀ a b : Fin 2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by decide
  by_contra hne
  have hν : ν 0 = 1 ∧ ν 1 = 0 := by
    rcases two (ν 0) (ν 1) (fun e => absurd (ν.injective e) (by decide)) with ⟨e0, e1⟩ | h
    · exact absurd (by rcases (by decide : ∀ f : Fin 2, f = 0 ∨ f = 1) f with rfl | rfl
                       exacts [e0, e1]) hne
    · exact h
  obtain ⟨φA, hφA, eA⟩ := H (0 : Fin 2)
  obtain ⟨φB, hφB, eB⟩ := H (1 : Fin 2)
  replace eA : ∀ x, torusRealization.toFun ⟨(1 : Fin 2), x⟩ =
      h (torusRealization.toFun ⟨(0 : Fin 2), φA x⟩) := fun x => by
    have e := (congrFun (congrArg torusDecorated.decoratedFace hν.1.symm) x).trans (congrFun eA x)
    exact (decoratedFace_torusDecorated (1 : Fin 2) x).symm.trans
      (e.trans (congrArg h (decoratedFace_torusDecorated (0 : Fin 2) (φA x))))
  replace eB : ∀ x, torusRealization.toFun ⟨(0 : Fin 2), x⟩ =
      h (torusRealization.toFun ⟨(1 : Fin 2), φB x⟩) := fun x => by
    have e := (congrFun (congrArg torusDecorated.decoratedFace hν.2.symm) x).trans (congrFun eB x)
    exact (decoratedFace_torusDecorated (0 : Fin 2) x).symm.trans
      (e.trans (congrArg h (decoratedFace_torusDecorated (1 : Fin 2) (φB x))))
  let a : C(I, ↥idealTriangle) := ⟨fun s => φA (segment02 s), φA.continuous.comp segment02.continuous⟩
  let b : C(I, ↥idealTriangle) := ⟨fun s => φB (segment20 s), φB.continuous.comp segment20.continuous⟩
  let γA : C(I, torusPunctured.carrier) := ⟨fun s => torusRealization.toFun ⟨(0 : Fin 2), a s⟩,
    torusRealization.toFun.continuous.comp (continuous_sigmaMk.comp a.continuous)⟩
  let γB : C(I, torusPunctured.carrier) := ⟨fun s => torusRealization.toFun ⟨(1 : Fin 2), b s⟩,
    torusRealization.toFun.continuous.comp (continuous_sigmaMk.comp b.continuous)⟩
  have hA : ∀ s, h (γA s) = torusRealization.toFun ⟨(1 : Fin 2), segment02 s⟩ :=
    fun s => (eA _).symm
  have hB : ∀ s, h (γB s) = torusRealization.toFun ⟨(0 : Fin 2), segment20 s⟩ :=
    fun s => (eB _).symm
  have s1 : torusRealization.toFun ⟨(1 : Fin 2), segment02 1⟩ =
      torusRealization.toFun ⟨(0 : Fin 2), segment20 0⟩ := by
    refine Subtype.ext ?_
    change torusMap ⟨1, _⟩ = torusMap ⟨0, _⟩
    rw [torusMap_apply, torusMap_apply, sq_zero, sq_one]
    simp [segment02, segment20, mk3, ang_zero, ang_one]
  have s2 : torusRealization.toFun ⟨(0 : Fin 2), segment20 1⟩ =
      torusRealization.toFun ⟨(1 : Fin 2), segment02 0⟩ := by
    refine Subtype.ext ?_
    change torusMap ⟨0, _⟩ = torusMap ⟨1, _⟩
    rw [torusMap_apply, torusMap_apply, sq_zero, sq_one]
    simp [segment02, segment20, mk3]
    norm_num [ang_zero, ang_one]
  have c1 : γA 1 = γB 0 := h.injective (by rw [hA, hB, s1])
  have c2 : γB 1 = γA 0 := h.injective (by rw [hA, hB, s2])
  have inv := dAng_add_dAng_of_homotopic
    (⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩ :
      C(torusPunctured.carrier, Circle))
    (normalClosure_isotopic_le (Subgroup.subset_normalClosure (isotopicThrough_top_iff.1 hh)))
    γA γB c1 c2
  simp only [ContinuousMap.coe_mk] at inv
  have lhsA : (fun s => (h (γA s)).1.1) =
      fun s => (torusRealization.toFun ⟨(1 : Fin 2), segment02 s⟩).1.1 :=
    funext fun s => congrArg (fun z : torusPunctured.carrier => z.1.1) (hA s)
  have lhsB : (fun s => (h (γB s)).1.1) =
      fun s => (torusRealization.toFun ⟨(0 : Fin 2), segment20 s⟩).1.1 :=
    funext fun s => congrArg (fun z : torusPunctured.carrier => z.1.1) (hB s)
  have rA : (fun s => ((ContinuousMap.id torusPunctured.carrier) (γA s)).1.1) =
      fun s => (torusRealization.toFun ⟨(0 : Fin 2), a s⟩).1.1 := rfl
  have rA' : (fun s => (γA s).1.1) =
      fun s => (torusRealization.toFun ⟨(0 : Fin 2), a s⟩).1.1 := rfl
  have rB' : (fun s => (γB s).1.1) =
      fun s => (torusRealization.toFun ⟨(1 : Fin 2), b s⟩).1.1 := rfl
  rw [lhsA, lhsB, rA', rB', dAng_fst_face, dAng_fst_face, dAng_fst_face, dAng_fst_face] at inv
  have m1 : (sq 0 (a 1).1).1 = (sq 1 (b 0).1).1 :=
    sq_fst_eq_of_toFun_eq (j := 2) (by decide)
      ((hφA _ 2).2 (by simp [segment02, mk3]))
      ((hφB _ 2).2 (by simp [segment20, segment02, mk3])) c1
  have a0 : (a 0).1.1 0 = 0 := (hφA _ 0).2 (by simp [segment02, mk3])
  have b1 : (b 1).1.1 0 = 0 := (hφB _ 0).2 (by simp [segment20, segment02, mk3])
  have m2 : (sq 0 (a 0).1).1 = 1 := by
    have := sum_three (a 0).1
    rw [sq_zero]; dsimp only; linarith
  have m3 : (sq 1 (b 1).1).1 = 0 := by rw [sq_one]; exact b1
  have v : 2 * Real.pi * (sq 1 (segment02 1).1).1 - 2 * Real.pi * (sq 1 (segment02 0).1).1 +
      (2 * Real.pi * (sq 0 (segment20 1).1).1 - 2 * Real.pi * (sq 0 (segment20 0).1).1) =
        2 * Real.pi := by
    simp [sq_zero, sq_one, segment02, segment20, mk3]
    ring
  rw [m1, m2, m3, v] at inv
  have := Real.pi_pos
  linarith

/-- The class of the two triangles of the punctured torus has exactly two triangles. -/
theorem classFace_torusDecorated_bijective :
    Function.Bijective (classFace (S := torusPunctured)
      ⟨torusDecorated, isPositive_torusDecorated⟩) := by
  refine ⟨fun f g e => ?_, fun t => ?_⟩
  · have hr := Quot.eqvGen_exact (congrArg Subtype.val e)
    have refl' : ∀ p, SameTriangle torusPunctured TorusTriangulation.orientation p p := fun p =>
      ⟨1, Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _), Equiv.refl _,
        fun _ => ⟨Homeomorph.refl _, fun _ _ => Iff.rfl, rfl⟩, rfl⟩
    obtain ⟨h, hh, ν, hν, e'⟩ := sameTriangle_of_eqvGen refl' hr
    exact (isCarriedBy_torusDecorated_eq_self hh hν f).symm.trans e'
  · exact classFace_surjective _ t

/-- The first and the second triangle of the punctured torus differ up to isotopy. -/
theorem classTriangle_torusDecorated_ne
    (hp : torusDecorated.IsPositive TorusTriangulation.orientation) :
    (Quot.mk _ ⟨⟨torusDecorated, hp⟩, (0 : Fin 2)⟩ :
        torusPunctured.ClassTriangle TorusTriangulation.orientation) ≠
      Quot.mk _ ⟨⟨torusDecorated, hp⟩, (1 : Fin 2)⟩ := fun e =>
  absurd (classFace_torusDecorated_bijective.1 (Subtype.ext e)) (by decide : (0 : Fin 2) ≠ 1)

/-- The elliptic involution keeps the counterclockwise orientation of the punctured torus: it is
the quarter turn of the torus taken twice. -/
theorem ellipticInvolution_mem_orientationPreserving :
    ellipticInvolution ∈ TorusTriangulation.orientation.orientationPreserving := by
  have key : ∀ φ : C(I × I, torusPunctured.carrier), IsEmbedding φ →
      TorusWinding.wind (toT2.comp
        ((ellipticInvolution : C(torusPunctured.carrier, torusPunctured.carrier)).comp φ)) =
      TorusWinding.wind (toT2.comp φ) := fun φ hφ => by
    have hneg : ∀ a : Circle, (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm a⁻¹ =
        -(AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm a := fun a => by
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_neg,
        ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
    let ψ : C(I × I, TorusWinding.T2) :=
      ⟨fun x => (-(toT2 (φ x)).2, (toT2 (φ x)).1), by fun_prop⟩
    have hinj : Function.Injective ψ := fun x y e => hφ.injective (isEmbedding_toT2.injective
      (Prod.ext (Prod.mk.inj e).2 (neg_injective (Prod.mk.inj e).1)))
    exact (TorusWinding.wind_rot hinj fun x =>
      Prod.ext (hneg (φ x).1.1) (hneg (φ x).1.2)).trans
        (TorusWinding.wind_rot (isEmbedding_toT2.comp hφ).injective fun _ => rfl)
  intro φ
  have hemb : IsEmbedding ((ellipticInvolution :
      C(torusPunctured.carrier, torusPunctured.carrier)).comp φ) ↔ IsEmbedding φ :=
    ellipticInvolution.isEmbedding.of_comp_iff
  constructor
  · rintro ⟨h₁, -, h₃⟩
    exact ⟨hemb.1 h₁, isEmbedding_toT2.comp (hemb.1 h₁), (key φ (hemb.1 h₁)).symm.trans h₃⟩
  · rintro ⟨hφ, -, h₃⟩
    exact ⟨hemb.2 hφ, isEmbedding_toT2.comp (hemb.2 hφ), (key φ hφ).trans h₃⟩

/-- A mapping class that fixes a class and moves its triangles: the elliptic involution carries
each of the two triangles of the punctured torus onto the other, distinguished corner to
distinguished corner. Its class fixes the class of the triangulation and its induced map exchanges
the two triangles, which differ up to isotopy. -/
theorem triangleMap_ellipticInvolution (f : Fin 2) :
    mappingClassAction TorusTriangulation.orientation
        (QuotientGroup.mk ⟨ellipticInvolution, ellipticInvolution_mem_orientationPreserving⟩)
        (Quot.mk _ ⟨torusDecorated, isPositive_torusDecorated⟩) =
      Quot.mk _ ⟨torusDecorated, isPositive_torusDecorated⟩ ∧
    (triangleMap TorusTriangulation.orientation
        (QuotientGroup.mk ⟨ellipticInvolution, ellipticInvolution_mem_orientationPreserving⟩)
        (Quot.mk _ ⟨torusDecorated, isPositive_torusDecorated⟩)
        (classFace ⟨torusDecorated, isPositive_torusDecorated⟩ f)).1 =
      (classFace ⟨torusDecorated, isPositive_torusDecorated⟩ (Equiv.swap (α := Fin 2) 0 1 f)).1 ∧
    (classFace (S := torusPunctured) ⟨torusDecorated, isPositive_torusDecorated⟩
        (Equiv.swap (α := Fin 2) 0 1 f)).1 ≠
      (classFace ⟨torusDecorated, isPositive_torusDecorated⟩ f).1 := by
  have key : ∀ (g : Fin 2) (x : ↥idealTriangle),
      (torusDecorated.decoratedFace (Equiv.swap (α := Fin 2) 0 1 g) x).1 =
        ((torusDecorated.decoratedFace g x).1.1⁻¹, (torusDecorated.decoratedFace g x).1.2⁻¹) := by
    intro g x
    rw [decoratedFace_torusDecorated, decoratedFace_torusDecorated]
    change torusMap ⟨_, x.1⟩ = ((torusMap ⟨g, x.1⟩).1⁻¹, (torusMap ⟨g, x.1⟩).2⁻¹)
    have hinv : ∀ s : ℝ, (ang (1 - s))⁻¹ = ang s := fun s =>
      (eq_inv_of_mul_eq_one_left (by rw [← ang_add, show s + (1 - s) = 1 by ring, ang_one])).symm
    have hs := sum_three x.1
    rcases (by decide : ∀ f : Fin 2, f = 0 ∨ f = 1) g with rfl | rfl
    · rw [Equiv.swap_apply_left]
      simp only [id_eq, torusMap_apply, sq_zero, sq_one]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [show x.1.1 1 + x.1.1 2 = 1 - x.1.1 0 by linarith, hinv]
      · rw [← hinv (1 - x.1.1 2), sub_sub_cancel]
    · rw [Equiv.swap_apply_right]
      simp only [id_eq, torusMap_apply, sq_zero, sq_one]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [show x.1.1 1 + x.1.1 2 = 1 - x.1.1 0 by linarith, ← hinv (1 - x.1.1 0),
          sub_sub_cancel]
      · rw [hinv]
  have hC : (ellipticInvolution • torusDecorated).IsCarriedBy torusDecorated 1
      (Equiv.swap (α := Fin 2) 0 1) := fun g =>
    ⟨Homeomorph.refl _, fun _ _ => Iff.rfl, funext fun x => Subtype.ext (key g x)⟩
  refine ⟨Quot.sound ⟨1, Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _), _, hC⟩,
    Quot.sound ⟨1, Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _), _, hC, rfl⟩, fun e => ?_⟩
  have e' := classFace_torusDecorated_bijective.1 (Subtype.ext e)
  exact (by decide : ∀ f : Fin 2, Equiv.swap (α := Fin 2) 0 1 f ≠ f) f e'

/-- The witness with the corner `1` distinguished in its face `1`. -/
def torusDecorated' : torusPunctured.DecoratedIdealTriangulation :=
  ⟨torusIdealTriangulation, ![0, 1]⟩

/-- The midpoint `(0, 1/2, 1/2)` of the side opposite the vertex `v₀`. -/
def oppositeMidpoint : ↥idealTriangle :=
  ⟨mk3 0 (1 / 2) (1 / 2) le_rfl (by norm_num) (by norm_num) (by norm_num), fun j => by
    fin_cases j <;> simp [mk3]⟩

/-- Isotopy sees the distinguished corners. On the punctured torus the two decorations `(0, 0)`
and `(0, 1)` of one ideal triangulation are not isotopic: a homeomorphism carrying the decorated
triangles of the first onto those of the second, sides onto sides, would send the point where
the sides opposite `v₀` of the two triangles are glued to a point on two different edges. -/
theorem not_isIsotopic_torusDecorated : ¬ IsIsotopic torusDecorated torusDecorated' := by
  rintro ⟨h, -, ν, hν⟩
  obtain ⟨φ₀, hφ₀, e₀⟩ := hν (0 : Fin 2)
  obtain ⟨φ₁, hφ₁, e₁⟩ := hν (1 : Fin 2)
  have hm : torusDecorated.decoratedFace (0 : Fin 2) oppositeMidpoint =
      torusDecorated.decoratedFace (1 : Fin 2) oppositeMidpoint := by
    refine Subtype.ext ?_
    change torusMap ⟨0, _⟩ = torusMap ⟨1, _⟩
    rw [torusMap_apply, torusMap_apply, sq_zero, sq_one]
    simp [oppositeMidpoint, mk3, torusDecorated]
    norm_num [ang_zero, ang_one]
  have hx : ∀ (φ : ↥idealTriangle ≃ₜ ↥idealTriangle),
      (∀ x j, (φ x).1.1 j = 0 ↔ x.1.1 j = 0) → (φ.symm oppositeMidpoint).1.1 0 = 0 := fun φ hφ =>
    (hφ _ 0).1 (by rw [φ.apply_symm_apply]; simp [oppositeMidpoint, mk3])
  have key : ∀ x : ↥idealTriangle, x.1.1 0 = 0 →
      (torusDecorated'.decoratedFace (0 : Fin 2) x).1.1 = 1 ∧
        (torusDecorated'.decoratedFace (1 : Fin 2) x).1.1 =
          (torusDecorated'.decoratedFace (1 : Fin 2) x).1.2 := fun x hx0 =>
    ⟨torusMap_fst_of 0 _ (by simpa [torusDecorated'] using hx0),
      torusMap_fst_eq_snd_of 1 _ (by simpa [torusDecorated'] using hx0)⟩
  have q₀ := congrFun e₀ (φ₀.symm oppositeMidpoint)
  have q₁ := congrFun e₁ (φ₁.symm oppositeMidpoint)
  simp only [Function.comp_apply, φ₀.apply_symm_apply, φ₁.apply_symm_apply] at q₀ q₁
  rw [← hm] at q₁
  have hq := q₀.trans q₁.symm
  have bad : ∀ x y : ↥idealTriangle, x.1.1 0 = 0 → y.1.1 0 = 0 →
      torusDecorated'.decoratedFace (0 : Fin 2) x ≠
        torusDecorated'.decoratedFace (1 : Fin 2) y := fun x y hx0 hy0 e => by
    have a₁ := (key x hx0).1
    have a₂ := (key y hy0).2
    rw [← e] at a₂
    exact mem_carrier.1 (torusDecorated'.decoratedFace (0 : Fin 2) x).2
      (Prod.ext a₁ (a₂.symm.trans a₁))
  have fin : ∀ a b : Fin 2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by decide
  rcases fin (ν (0 : Fin 2)) (ν (1 : Fin 2))
    (fun e => absurd (ν.injective e) (show (0 : Fin 2) ≠ 1 by decide)) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b] at hq
    exact bad _ _ (hx φ₀ hφ₀) (hx φ₁ hφ₁) hq
  · rw [a, b] at hq
    exact bad _ _ (hx φ₁ hφ₁) (hx φ₀ hφ₀) hq.symm

end SkeinTeichmullerDecoratedSanity
