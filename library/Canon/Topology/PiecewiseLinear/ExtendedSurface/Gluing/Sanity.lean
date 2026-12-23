/-
Tests of gluing of extended surfaces: a pair of pants and a disc glue to an annulus.
-/
import Canon.Models.PLExtendedSurface
import Canon.Topology.PiecewiseLinear.ExtendedSurface.DisjointUnion.Sanity
import Canon.Topology.PiecewiseLinear.ExtendedSurface.Gluing

noncomputable section

namespace PLExtendedSurfaceGluingSanity

open Geometry Geometry.SimplicialComplex Set Topology Given_8f384dc2 PLExtendedSurfaceModel
open PLExtendedSurface

variable {Y : PLExtendedSurface} (G : Y.GluingInvolution)

/-- Matching is symmetric. -/
theorem matches_symm {x y : Y.carrier} (h : G.Matches x y) : G.Matches y x := by
  obtain ⟨i, hi, s, t, ht, rfl, rfl⟩ := h
  refine ⟨G.perm i, fun h' => hi (G.perm.injective h'), t, s, ?_, rfl, by rw [show G.perm (G.perm i) = i from G.2 i]⟩
  ext k
  rw [ht]
  simp [Finsupp.equivMapDomain_apply, GluingInvolution.circleReflection]

/-- No point is matched with itself: the involution has no fixed points. -/
theorem matches_ne {x y : Y.carrier} (h : G.Matches x y) : x ≠ y := by
  obtain ⟨i, hi, s, t, -, rfl, rfl⟩ := h
  exact fun he => Set.disjoint_left.1 (Y.param_disjoint (Ne.symm hi)) ⟨s, rfl⟩ ⟨t, he.symm⟩

/-- A point is matched with at most one point. -/
theorem matches_unique {x y z : Y.carrier} (h : G.Matches x y) (h' : G.Matches x z) : y = z := by
  obtain ⟨i, hi, s, t, ht, rfl, rfl⟩ := h
  obtain ⟨i', hi', s', t', ht', he, rfl⟩ := h'
  obtain rfl : i = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨s, rfl⟩ ⟨s', he.symm⟩
  obtain rfl := (Y.param i).injective he
  rw [Subtype.ext (ht.trans ht'.symm)]

/-- The reflection of the circle fixes one vertex and exchanges the other two. -/
theorem circleReflection_vertices : GluingInvolution.circleReflection 0 = 0 ∧
    GluingInvolution.circleReflection 1 = 2 := by
  unfold GluingInvolution.circleReflection; decide

/-- Halving towards a corner is a shrinking. -/
theorem isShrinking_half : GluingInvolution.IsShrinking fun x : stdPLTriangle =>
    ⟨(1 / 2 : ℝ) • (stdSimplex.vertex 0 : stdPLTriangle) + (1 / 2 : ℝ) • (x : Fin (2 + 1) → ℝ),
      convex_stdSimplex ℝ (Fin (2 + 1)) (stdSimplex.vertex 0 : stdPLTriangle).2 x.2
        (by norm_num) (by norm_num) (by norm_num)⟩ :=
  ⟨stdSimplex.vertex 0, 1 / 2, by norm_num, by norm_num, fun x => by norm_num; rfl⟩

/-- In the glued space two points agree exactly when they are equal or matched. -/
theorem gluedMap_eq_iff (x y : Y.carrier) :
    G.gluedMap x = G.gluedMap y ↔ x = y ∨ G.Matches x y := by
  refine ⟨fun h => ?_, ?_⟩
  · have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel a b h => exact Or.inr h
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (matches_symm G h)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | h
      · exact ih2
      · rcases ih2 with rfl | h'
        · exact Or.inr h
        · exact Or.inl (matches_unique G (matches_symm G h) h')
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

open scoped Classical in
/-- The gluing of the third circle of the pair of pants to the circle of the disc. -/
def capping : pantsDisc.GluingInvolution :=
  ⟨Cap.tauW, fun i => @Equiv.swap_apply_self _ (fun a b => Classical.propDecidable (a = b)) _ _ i⟩

/-- The capping matches the points that `ExtendedSurface.GluingRel` identifies for its
permutation, an involution. -/
theorem capping_matches_eq : capping.Matches = Cap.SW.GluingRel Cap.tauW := by
  funext x y
  exact propext ⟨fun ⟨i, hi, h⟩ => ⟨i, ⟨hi, capping.2 i⟩, h⟩, fun ⟨i, hi, h⟩ => ⟨i, hi.1, h⟩⟩

open scoped Classical in
/-- The reflection: on the glued circles the vertex `0` meets `0`, and `1` meets `2`. -/
theorem capping_vertices (k : Fin 3) (hs ht) :
    capping.Matches (pantsDisc.param (Sum.inl 2) ⟨Finsupp.single k 1, hs⟩)
      (pantsDisc.param (Sum.inr 0) ⟨Finsupp.single (Equiv.swap 1 2 k) 1, ht⟩) := by
  refine ⟨Sum.inl 2, ?_, ⟨Finsupp.single k 1, hs⟩,
    ⟨Finsupp.single (Equiv.swap 1 2 k) 1, ht⟩, ?_, rfl, ?_⟩
  · show Cap.tauW (Sum.inl 2) ≠ Sum.inl 2
    rw [Cap.tauW_l]; simp
  · show Finsupp.single _ (1 : ℝ) = _
    rw [Finsupp.equivMapDomain_single]; rfl
  · show _ = pantsDisc.param (Cap.tauW (Sum.inl 2)) _
    rw [Cap.tauW_l]

open scoped Classical in
/-- A pair of pants capped off by a disc is the annulus, with `q_* L` the whole first homology. -/
theorem capping_isGluing : capping.IsGluing annulus Cap.Qc := by
  refine ⟨isPL_push _ _ Cap.qf Cap.hQ, Cap.Qc_surj, fun x y => ⟨fun h => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rcases Cap.SW_cases x with ⟨a, rfl⟩ | ⟨d, rfl⟩ <;> rcases Cap.SW_cases y with ⟨a', rfl⟩ | ⟨d', rfl⟩
    · rw [Cap.Qc_J1c, Cap.Qc_J1c] at h; exact Or.inl (by rw [Cap.Ic_inj h])
    · rw [Cap.Qc_J1c, Cap.Qc_J2c] at h; exact Or.inr (capping_matches_eq ▸ Cap.glue_rel a d' h)
    · rw [Cap.Qc_J2c, Cap.Qc_J1c] at h
      exact Or.inr (matches_symm capping (capping_matches_eq ▸ Cap.glue_rel a' d h.symm))
    · rw [Cap.Qc_J2c, Cap.Qc_J2c] at h; exact Or.inl (by rw [Cap.Kc_inj h])
  · rintro (rfl | h)
    · rfl
    · exact Cap.Qc_rel _ _ (capping_matches_eq ▸ h)
  · rintro c ⟨c₀, hc₀, h, ⟨p, s, hs0, hs1, hh⟩, hcs⟩ -
    have hpos : Cap.SA.IsPositiveChart (Cap.Qc.comp c₀) :=
      Cap.posChart_push (h₁ := Cap.surfOK_W) (hM₁ := Cap.manW) (hok₁ := Cap.sgnW)
        (hc₁ := ⟨_, _, Cap.isCertW⟩) (h₂ := Cap.surfOK_A) (hM₂ := Cap.manA) (hok₂ := Cap.sgnA)
        (hc₂ := ⟨_, _, Cap.isCertA⟩) Cap.qf Cap.hQ Cap.sgQ c₀ hc₀
    refine ⟨Cap.Qc.comp c₀, hpos, ?_⟩
    obtain ⟨v, hv, hx⟩ := hpos
    have hinj : Function.Injective (Cap.Qc.comp c₀) := by
      have := Cap.posChart_inj (Cap.TA.map Cap.tri) Cap.posP v hv
        (fun x => ((Cap.Qc.comp c₀ x : Cap.XA) : Cap.E 9)) hx
      exact fun x y hxy => this (congrArg Subtype.val hxy)
    exact Relation.ReflTransGen.single (Cap.subchart_isotopy (Cap.Qc.comp c₀) hinj p s hs0 hs1
      (Cap.Qc.comp c) (fun x y hy => congrArg Cap.Qc
        ((hcs x).trans (congrArg c₀ (Subtype.ext ((hh x).trans hy.symm))))))
  · intro j
    exact ⟨Sum.inl (Fin.castSucc j), Cap.tau_fix j, fun s => by
      show Cap.SA.param j s = Cap.Qc (Cap.SW.param _ s)
      rw [← Cap.J1c_param, Cap.Qc_J1c, Cap.Ic_param]⟩
  · rintro (c | c) hc
    · have hc2 : c ≠ 2 := fun h2 => by
        subst h2
        rw [show capping.perm (Sum.inl 2) = Sum.inr 0 from Cap.tauW_l] at hc
        exact Sum.inr_ne_inl hc
      obtain ⟨j, rfl⟩ : ∃ j : Fin 2, Fin.castSucc j = c :=
        (show ∀ c : Fin 3, c ≠ 2 → ∃ j : Fin 2, Fin.castSucc j = c by decide) c hc2
      exact ⟨j, fun s => by
        show Cap.SA.param j s = Cap.Qc (Cap.SW.param _ s)
        rw [← Cap.J1c_param, Cap.Qc_J1c, Cap.Ic_param]⟩
    · exfalso
      obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
      rw [show capping.perm (Sum.inr 0) = Sum.inl 2 from Cap.tauW_r] at hc
      exact Sum.inl_ne_inr hc
  · show (⊤ : Submodule ℝ (realH1 Cap.XA)) = (⊤ : Submodule ℝ (realH1 Cap.XW)).map (realH1Map Cap.Qc)
    rw [Submodule.map_top, LinearMap.range_eq_top.2 Cap.Qc_h1_surj]

open scoped Classical in
/-- The glued space of the capping is an annulus and `L_g` is its whole first homology. -/
theorem capping_gluedSpace : Nonempty (annulus.carrier ≃ₜ capping.GluedSpace) ∧
    capping.gluedLagrangian = ⊤ := by
  suffices h : ∀ R : pantsDisc.carrier → pantsDisc.carrier → Prop,
      R = Cap.SW.GluingRel Cap.tauW → Nonempty (annulus.carrier ≃ₜ Quot R) ∧
        pantsDisc.lagrangian.map (realH1Map ⟨Quot.mk R, continuous_quot_mk⟩) = ⊤ from
    h _ capping_matches_eq
  rintro R rfl
  refine ⟨⟨Cap.gluH⟩, ?_⟩
  show (⊤ : Submodule ℝ (realH1 Cap.XW)).map (realH1Map (Cap.SW.gluingMap Cap.tauW)) = ⊤
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.2 Cap.glue_h1_surj

open scoped Classical in
/-- The identity map glues nothing, so it is not the gluing. -/
theorem id_not_isGluing :
    ¬ capping.IsGluing pantsDisc (ContinuousMap.id pantsDisc.carrier) := by
  rintro ⟨-, -, hq, -⟩
  let s : stdPLCircle := ⟨Finsupp.single 0 1, (Cap.mem_stdBoundary2 _).2
    ⟨fun k => by rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp, 1, by simp⟩⟩
  have h := capping_vertices 0 s.2 (by rw [Equiv.swap_apply_of_ne_of_ne] <;> [exact s.2; decide; decide])
  exact matches_ne capping h ((hq _ _).2 (Or.inr h))

/-- A positive chart is injective: the vertices of a triangle are affinely independent. -/
theorem injective_of_isPositiveChart {c : C(stdPLTriangle, Y.carrier)}
    (hc : Y.IsPositiveChart c) : Function.Injective c := by
  obtain ⟨v, hv, hx⟩ := hc
  have hf : Y.pl.complex.IsOrderedFace v := by
    by_contra hn
    rw [Y.orientation.toFun_eq_zero v hn] at hv
    exact zero_ne_one hv
  obtain ⟨hvi, hvf⟩ := hf
  have hmem : ∀ i, v i ∈ Finset.univ.image v :=
    fun i => Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
  let emb : Fin (2 + 1) ↪ {z // z ∈ Finset.univ.image v} :=
    ⟨fun i => ⟨v i, hmem i⟩, fun a b hab => hvi (congrArg Subtype.val hab)⟩
  have hind : AffineIndependent ℝ (fun i => (emb i : EuclideanSpace ℝ (Fin Y.pl.N))) :=
    (Y.pl.complex.indep hvf).comp_embedding emb
  intro x y hxy
  have hx' := hx x
  rw [hxy, hx y] at hx'
  have hsum : ∑ i, ((x : Fin (2 + 1) → ℝ) i - (y : Fin (2 + 1) → ℝ) i) • v i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hx', sub_self]
  refine Subtype.ext (funext fun i => sub_eq_zero.1 (affineIndependent_iff.1 hind Finset.univ
    _ ?_ hsum i (Finset.mem_univ i)))
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact x.2.2.trans y.2.2.symm

/-- With no circle moved nothing is glued, and the identity is a gluing. -/
theorem trivial_isGluing (Y : PLExtendedSurface) :
    GluingInvolution.IsGluing (⟨1, fun _ => rfl⟩ : Y.GluingInvolution) Y
      (ContinuousMap.id Y.carrier) := by
  refine ⟨(Homeo.refl Y).2.1, Function.surjective_id, fun x y => ⟨Or.inl, ?_⟩, ?_,
    fun j => ⟨j, rfl, fun _ => rfl⟩, fun i _ => ⟨i, fun _ => rfl⟩, ?_⟩
  · rintro (h | ⟨i, hi, -⟩)
    · exact h
    · exact absurd rfl hi
  · rintro c ⟨c₀, hc₀, h, ⟨p, s, hs0, hs1, hh⟩, hcs⟩ -
    refine ⟨c₀, hc₀, Relation.ReflTransGen.single ?_⟩
    have hinj : Function.Injective c₀ := injective_of_isPositiveChart hc₀
    have : T2Space Y.carrier := Y.pl.homeo.t2Space
    exact Cap.subchart_isotopy c₀ hinj p s hs0 hs1 _ fun x y hy =>
      (hcs x).trans (congrArg c₀ (Subtype.ext ((hh x).trans hy.symm)))
  · rw [realH1Map_id, Submodule.map_id]

open scoped Classical in
/-- `([id], n)_g = ([id], n)`, and the integer is kept. -/
theorem id_isGluedMorphism (n m : ℤ) :
    capping.IsGluedMorphism annulus Cap.Qc ⟨Quot.mk _ (Homeo.refl pantsDisc), n⟩
      ⟨Quot.mk _ (Homeo.refl annulus), m⟩ ↔ m = n :=
  ⟨fun h => h.2.1, fun h => ⟨capping_isGluing, h, Homeo.refl _, Homeo.refl _, rfl, rfl,
    fun _ _ => Iff.rfl, fun _ => rfl⟩⟩

/-- The glued homeomorphism is determined by the given one. -/
theorem glued_homeo_unique {W : PLExtendedSurface} {q : C(Y.carrier, W.carrier)}
    (hq : G.IsGluing W q) (f : Homeo Y Y) (f₁ f₂ : Homeo W W)
    (h₁ : ∀ y, f₁.toHomeomorph (q y) = q (f.toHomeomorph y))
    (h₂ : ∀ y, f₂.toHomeomorph (q y) = q (f.toHomeomorph y)) :
    f₁.toHomeomorph = f₂.toHomeomorph := by
  ext w
  obtain ⟨y, rfl⟩ := hq.2.1 w
  rw [h₁, h₂]

/-- A gluing is the quotient: its carrier is the glued space, compatibly with the two quotient
maps, and its Lagrangian corresponds to `q_* L`. -/
theorem exists_homeomorph_gluedSpace {W : PLExtendedSurface} {q : C(Y.carrier, W.carrier)}
    (hq : G.IsGluing W q) : ∃ e : G.GluedSpace ≃ₜ W.carrier, (∀ y, e (G.gluedMap y) = q y) ∧
      W.lagrangian = G.gluedLagrangian.map (realH1Map ⟨e, e.continuous⟩) := by
  obtain ⟨-, hs, hrel, -, -, -, hL⟩ := hq
  have hK : IsCompact Y.pl.complex.space := by
    rw [SimplicialComplex.space]
    exact Y.pl.isCombinatorialManifoldWithBoundary.1.isCompact_biUnion
      fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have := isCompact_iff_compactSpace.1 hK
  have : CompactSpace Y.carrier := Y.pl.homeo.compactSpace
  have : T2Space W.carrier := W.pl.homeo.t2Space
  have : CompactSpace G.GluedSpace := Quot.compactSpace
  let f : G.GluedSpace → W.carrier := Quot.lift q fun x y h => (hrel x y).2 (Or.inr h)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quot.ind with | _ x => ?_
      induction b using Quot.ind with | _ y => ?_
      intro h
      rcases (hrel x y).1 h with rfl | h'
      · rfl
      · exact Quot.sound h'
    · intro w
      obtain ⟨y, rfl⟩ := hs w
      exact ⟨Quot.mk _ y, rfl⟩
  let e : G.GluedSpace ≃ₜ W.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) (continuous_quot_lift _ q.continuous)
  refine ⟨e, fun y => rfl, ?_⟩
  rw [hL, GluingInvolution.gluedLagrangian, ← Submodule.map_comp, ← realH1Map_comp]
  rfl

open scoped Classical in
/-- The Lagrangian of a gluing is `q_* L`: gluing nothing to the torus with its meridian does not
give the torus with its longitude. -/
theorem torusLong_not_gluing :
    ¬ GluingInvolution.IsGluing (⟨1, fun _ => rfl⟩ : torus.GluingInvolution)
      PLExtendedSurfaceUnionSanity.torusLong (ContinuousMap.id LagrangianTorusModel.torus2) := by
  intro h
  have hL : LagrangianTorusModel.torusLine 0 1 = LagrangianTorusModel.meridianLine :=
    h.2.2.2.2.2.2.trans (show LagrangianTorusModel.meridianLine.map
        (realH1Map (ContinuousMap.id LagrangianTorusModel.torus2)) = _ by
      rw [realH1Map_id, Submodule.map_id])
  refine LagrangianTorusModel.longitude_not_mem_meridianLine (hL ▸ ?_)
  exact Submodule.mem_span_singleton.2 ⟨1, by simp⟩

end PLExtendedSurfaceGluingSanity

end
