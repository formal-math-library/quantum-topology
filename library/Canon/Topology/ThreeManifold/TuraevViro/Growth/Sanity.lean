import Canon.Topology.ThreeManifold.TuraevViro.Growth
import Canon.Manifold3.DehnFilling
import Canon.Manifold3.InvertibleCablingSpace
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.ThickenedTorusEnds
import Canon.Lemmas.Manifold3.ThickenedTorusVolume
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Lemmas.Topology.SolidTorusUnion

noncomputable section

open Set Topology Real
open scoped Manifold

/-- The 3-sphere `S³ ⊂ ℝ⁴`. -/
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) (1 : ℝ)

namespace DehnFilling

variable {S ι : Type*} [TopologicalSpace S] (b : ι → C(Circle × Circle, S))

/-- The meridian point `(z, u)` of the `i`-th solid torus is glued to `b i (z, u)`. -/
theorem mk_inr_eq (i : ι) (z u : Circle) :
    (Quot.mk _ (.inr ⟨i, z, ⟨u, by simp [Circle.norm_coe]⟩⟩) : DehnFilling b) =
      Quot.mk _ (.inl (b i (z, u))) :=
  Quot.sound ⟨i, z, u, rfl, rfl⟩

/-- `S` embeds in its Dehn filling (as a set map): the inclusion is injective. -/
theorem mk_inl_injective :
    Function.Injective fun x : S => (Quot.mk _ (.inl x) : DehnFilling b) := by
  intro x y h
  have hxy : ({x} : Set S) = {y} := by
    refine congrArg (Quot.lift (fun p : S ⊕ Σ _ : ι, Circle × Metric.closedBall (0 : ℂ) 1 =>
      Sum.elim (fun s => ({s} : Set S))
        (fun q => {s | ∃ u : Circle, (u : ℂ) = (q.2.2 : ℂ) ∧ s = b q.1 (q.2.1, u)}) p) ?_) h
    rintro _ _ ⟨i, z, u, rfl, rfl⟩
    ext s
    constructor
    · rintro ⟨u', hu', rfl⟩
      obtain rfl : u' = u := Circle.ext hu'
      exact rfl
    · intro hs
      exact ⟨u, rfl, hs⟩
  exact Set.singleton_eq_singleton_iff.1 hxy

end DehnFilling

namespace TwistedIBundleKleinBottle

/-- The class of a point of `[0, 1] × S¹ × [-1, 1]`. -/
abbrev mk (p : unitInterval × UnitAddCircle × Icc (-1 : ℝ) 1) : TwistedIBundleKleinBottle :=
  Quot.mk _ p

/-- A point's coordinates, with `t = 1` moved to `t = 0` by `(y, z) ↦ (-y, -z)`. -/
private def coords (p : unitInterval × UnitAddCircle × Icc (-1 : ℝ) 1) : ℝ × UnitAddCircle × ℝ :=
  if (p.1 : ℝ) = 1 then (0, -p.2.1, -(p.2.2 : ℝ)) else (p.1, p.2.1, p.2.2)

/-- `coords` is constant on classes. -/
private def coordsQ : TwistedIBundleKleinBottle → ℝ × UnitAddCircle × ℝ :=
  Quot.lift coords (by
    rintro p q ⟨hp, hq, hy, hz⟩
    simp [coords, hp, hq, hy, hz])

/-- The boundary `[0, 1] × S¹ × {±1}` of `K² ×~ I` is connected (a single torus, not two). -/
theorem isConnected_boundary :
    IsConnected (range (fun p : unitInterval × UnitAddCircle => mk (p.1, p.2, ⟨1, by norm_num⟩)) ∪
      range (fun p : unitInterval × UnitAddCircle => mk (p.1, p.2, ⟨-1, by norm_num⟩))) := by
  refine IsConnected.union ⟨mk (1, 0, ⟨1, by norm_num⟩), ⟨(1, 0), rfl⟩, ⟨(0, 0), ?_⟩⟩
    (isConnected_range ?_) (isConnected_range ?_)
  · exact (Quot.sound ⟨by simp, by simp, by simp, by simp⟩).symm
  · exact continuous_quot_mk.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  · exact continuous_quot_mk.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- Points with `0 < t < 1` are identified with nothing else. -/
theorem mk_injOn_interior : InjOn mk {p | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1} := by
  intro p hp q hq h
  have h' : coords p = coords q := congrArg coordsQ h
  simp only [coords, if_neg hp.2.ne, if_neg hq.2.ne, Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  exact Prod.ext (Subtype.ext h1) (Prod.ext h2 (Subtype.ext h3))

/-- The gluing reflects the circle: `(1, y, 0)` and `(0, y, 0)` are distinct when `y ≠ -y`. -/
theorem mk_one_ne_mk_zero (y : UnitAddCircle) (hy : y ≠ -y) :
    mk (1, y, ⟨0, by norm_num⟩) ≠ mk (0, y, ⟨0, by norm_num⟩) := by
  intro h
  have h' := congrArg (Quot.lift (fun p : unitInterval × UnitAddCircle × Icc (-1 : ℝ) 1 =>
    if (p.1 : ℝ) = 1 then -p.2.1 else p.2.1) (by
      rintro p q ⟨hp, hq, hpq, -⟩
      simp only [hp, hq, hpq, if_true, zero_ne_one, if_false])) h
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, if_true, zero_ne_one, if_false] at h'
  exact hy h'.symm

end TwistedIBundleKleinBottle

namespace DehnFilling

open SolidTorusUnion (boundaryPoint)

section Pieces

variable {S ι : Type*} [TopologicalSpace S] (b : ι → C(Circle × Circle, S))

/-- The points of `S` that a point of the pieces stands for: the point itself, or the point of
`S` a boundary point of a solid torus is glued to; none for the interior points of the solid
tori. -/
private def spacePoints (p : S ⊕ Σ _ : ι, Circle × Metric.closedBall (0 : ℂ) 1) : Set S :=
  Sum.elim (fun s => ({s} : Set S))
    (fun q => {s | ∃ u : Circle, (u : ℂ) = (q.2.2 : ℂ) ∧ s = b q.1 (q.2.1, u)}) p

/-- The points of `S` in a class of the filling. -/
private def spacePointsQ : DehnFilling b → Set S :=
  Quot.lift (spacePoints b) (by
    rintro _ _ ⟨i, z, u, rfl, rfl⟩
    ext s
    constructor
    · rintro ⟨u', hu', rfl⟩
      obtain rfl : u' = u := Circle.ext hu'
      exact rfl
    · intro hs
      exact ⟨u, rfl, hs⟩)

open Classical in
/-- The interior points of the solid tori are classes of their own. -/
private def interiorQ : DehnFilling b → Option (Σ _ : ι, Circle × Metric.closedBall (0 : ℂ) 1) :=
  Quot.lift (Sum.elim (fun _ => none) fun q => if ‖(q.2.2 : ℂ)‖ < 1 then some q else none) (by
    rintro _ _ ⟨i, z, u, rfl, rfl⟩
    simp [Circle.norm_coe])

/-- The filling is made of `S` and the solid tori. -/
theorem range_ofSpace_union_iUnion_range_ofSolidTorus :
    range (ofSpace b) ∪ ⋃ i, range (ofSolidTorus b i) = univ := by
  refine eq_univ_of_forall ?_
  rintro ⟨s | ⟨i, p⟩⟩
  · exact Or.inl ⟨s, rfl⟩
  · exact Or.inr (mem_iUnion.2 ⟨i, p, rfl⟩)

/-- A point of the `i`-th solid torus is a point of `S` in the filling exactly when it lies on
the boundary torus, and then it is the point `b i (z, u)`: the boundary torus is glued by `b i`,
and nothing else is glued. -/
theorem ofSolidTorus_eq_ofSpace_iff (i : ι) (z : Circle) (w : Metric.closedBall (0 : ℂ) 1)
    (s : S) : ofSolidTorus b i (z, w) = ofSpace b s ↔
      ∃ u : Circle, (u : ℂ) = (w : ℂ) ∧ s = b i (z, u) := by
  constructor
  · intro h
    have h' : spacePointsQ b (ofSolidTorus b i (z, w)) = spacePointsQ b (ofSpace b s) :=
      congrArg _ h
    have hs : s ∈ spacePointsQ b (ofSolidTorus b i (z, w)) := by rw [h']; exact rfl
    exact hs
  · rintro ⟨u, hu, rfl⟩
    obtain rfl : w = boundaryPoint u := Subtype.ext hu.symm
    exact Quot.sound ⟨i, z, u, rfl, rfl⟩

/-- Something that is not glued: a point of the open solid torus `S¹ × int D²` is not a point of
`S` in the filling; the filling is more than `S`. -/
theorem ofSolidTorus_ne_ofSpace (i : ι) (z : Circle) (w : Metric.closedBall (0 : ℂ) 1)
    (hw : ‖(w : ℂ)‖ < 1) (s : S) : ofSolidTorus b i (z, w) ≠ ofSpace b s := by
  intro h
  obtain ⟨u, hu, -⟩ := (ofSolidTorus_eq_ofSpace_iff b i z w s).1 h
  rw [← hu, Circle.norm_coe] at hw
  exact lt_irrefl _ hw

/-- The source's case: when the maps `b i` embed disjoint tori, the solid tori embed in the
filling (as a set map), so that the filling is `S` with a solid torus attached along each torus
`b i (S¹ × S¹)`. -/
theorem ofSolidTorus_injective (hb : ∀ i, Function.Injective (b i))
    (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    Function.Injective fun q : Σ _ : ι, Circle × Metric.closedBall (0 : ℂ) 1 =>
      ofSolidTorus b q.1 q.2 := by
  classical
  rintro ⟨i, z, w⟩ ⟨j, z', w'⟩ h
  have hI : interiorQ b (ofSolidTorus b i (z, w)) = interiorQ b (ofSolidTorus b j (z', w')) :=
    congrArg _ h
  have hT : spacePointsQ b (ofSolidTorus b i (z, w)) = spacePointsQ b (ofSolidTorus b j (z', w')) :=
    congrArg _ h
  simp only [interiorQ, ofSolidTorus, Sum.elim_inr] at hI
  by_cases hw : ‖(w : ℂ)‖ < 1
  · rw [if_pos hw] at hI
    by_cases hw' : ‖(w' : ℂ)‖ < 1
    · rw [if_pos hw'] at hI
      exact Option.some_injective _ hI
    · rw [if_neg hw'] at hI
      exact absurd hI (by simp)
  · have hw1 : ‖(w : ℂ)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 w.2) (not_lt.1 hw)
    let u : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩
    have hmem : b i (z, u) ∈ spacePointsQ b (ofSolidTorus b i (z, w)) := ⟨u, rfl, rfl⟩
    rw [hT] at hmem
    obtain ⟨u', hu', he⟩ := hmem
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (mem_range_self (z, u)) (he ▸ mem_range_self (z', u'))
    subst hij
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hb i he)
    have hww' : w = w' := Subtype.ext hu'
    rw [hww']

/-- The defining property of a Dehn filling: the meridian of the `i`-th new solid torus is glued
to the curve `u ↦ b i (z, u)` of `S`, so this curve bounds a disc in the filling, the meridian
disc `{z} × D²`. -/
theorem exists_disc_bounded_by_slope (i : ι) (z : Circle) :
    ∃ f : C(Metric.closedBall (0 : ℂ) 1, DehnFilling b),
      (∀ u : Circle, f (boundaryPoint u) = ofSpace b (b i (z, u))) ∧
        ∀ w w' : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → f w = f w' → w = w' := by
  classical
  refine ⟨⟨fun w => ofSolidTorus b i (z, w), continuous_quot_mk.comp (continuous_inr.comp
    (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id)))⟩, fun u => ?_,
    fun w w' hw h => ?_⟩
  · exact Quot.sound ⟨i, z, u, rfl, rfl⟩
  · have hI : interiorQ b (ofSolidTorus b i (z, w)) = interiorQ b (ofSolidTorus b i (z, w')) :=
      congrArg _ h
    simp only [interiorQ, ofSolidTorus, Sum.elim_inr] at hI
    rw [if_pos hw] at hI
    by_cases hw' : ‖(w' : ℂ)‖ < 1
    · rw [if_pos hw'] at hI
      have := Option.some_injective _ hI
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at this
      exact this
    · rw [if_neg hw'] at hI
      exact absurd hI (by simp)

/-- The source's case in full: when `S` is Hausdorff and the maps `b i` are injective with
pairwise disjoint images, the inclusions of `S` and of the solid tori are gluing maps in the
sense of `Manifold3.IsDehnFillingGluing`: closed embeddings that cover the filling, the solid
tori pairwise disjoint, the `i`-th one meeting `S` exactly in the torus `b i (S¹ × S¹)`, its
boundary torus, with its meridian glued to the curve `u ↦ b i (1, u)`. -/
theorem isDehnFillingGluing [Finite ι] [T2Space S] (hb : ∀ i, Function.Injective (b i))
    (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    Manifold3.IsDehnFillingGluing (ofSpace b) (fun i p => ofSolidTorus b i (p.2, p.1))
      (fun i => range (b i)) fun i u => b i (1, u) := by
  have hbc : ∀ i, IsClosedEmbedding (b i) := fun i => (b i).continuous.isClosedEmbedding (hb i)
  have hinj := ofSolidTorus_injective b hb hdisj
  have hglue : ∀ (i : ι) (q : Circle × Circle),
      ofSolidTorus b i (q.1, boundaryPoint q.2) = ofSpace b (b i q) :=
    fun i q => Quot.sound ⟨i, q.1, q.2, rfl, rfl⟩
  have hcd : Continuous fun q : Circle × Circle => (q.1, boundaryPoint q.2) :=
    continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
  have hcg : ∀ i, Continuous fun p : Metric.closedBall (0 : ℂ) 1 × Circle =>
      ofSolidTorus b i (p.2, p.1) := fun i =>
    continuous_quot_mk.comp (continuous_inr.comp
      (continuous_sigmaMk.comp (continuous_snd.prodMk continuous_fst)))
  refine ⟨?_, fun i => ?_, fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_, fun i u => ?_⟩
  · refine IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_quot_mk.comp continuous_inl) (mk_inl_injective b) fun C hC => ?_
    refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
    · convert hC using 1
      ext s
      exact ⟨fun ⟨s', hs', h⟩ => mk_inl_injective b h ▸ hs', fun hs => ⟨s, hs, rfl⟩⟩
    · refine isClosed_sigma_iff.2 fun i => ?_
      convert ((hC.preimage (b i).continuous).isCompact.image hcd).isClosed using 1
      ext ⟨z, w⟩
      constructor
      · rintro ⟨s, hs, h⟩
        obtain ⟨u, hu, rfl⟩ := (ofSolidTorus_eq_ofSpace_iff b i z w s).1 h.symm
        exact ⟨(z, u), hs, Prod.ext rfl (Subtype.ext hu)⟩
      · rintro ⟨q, hq, h⟩
        exact ⟨b i q, hq, (hglue i q).symm.trans (congrArg (ofSolidTorus b i) h)⟩
  · refine IsClosedEmbedding.of_continuous_injective_isClosedMap (hcg i) (fun p q h => ?_)
      fun C hC => ?_
    · have h' := hinj (a₁ := ⟨i, (p.2, p.1)⟩) (a₂ := ⟨i, (q.2, q.1)⟩) h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h'
      exact Prod.ext h'.2 h'.1
    · refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
      · convert (hbc i).isClosedMap _ (hC.preimage
          (hcd.snd.prodMk hcd.fst : Continuous fun q : Circle × Circle =>
            (boundaryPoint q.2, q.1))) using 1
        ext s
        constructor
        · rintro ⟨p, hp, h⟩
          obtain ⟨u, hu, rfl⟩ := (ofSolidTorus_eq_ofSpace_iff b i p.2 p.1 s).1 h
          refine ⟨(p.2, u), ?_, rfl⟩
          have : (boundaryPoint u, p.2) = p := Prod.ext (Subtype.ext hu) rfl
          exact this ▸ hp
        · rintro ⟨q, hq, rfl⟩
          exact ⟨(boundaryPoint q.2, q.1), hq, hglue i q⟩
      · refine isClosed_sigma_iff.2 fun k => ?_
        by_cases hik : k = i
        · subst hik
          convert hC.preimage (continuous_snd.prodMk continuous_fst :
            Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 => (p.2, p.1)) using 1
          ext p
          constructor
          · rintro ⟨q, hq, h⟩
            have h' := hinj (a₁ := ⟨k, (q.2, q.1)⟩) (a₂ := ⟨k, p⟩) h
            simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
            rw [← h']
            exact hq
          · intro hp
            exact ⟨(p.2, p.1), hp, rfl⟩
        · convert isClosed_empty using 1
          ext p
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨q, -, h⟩
          have h' := hinj (a₁ := ⟨i, (q.2, q.1)⟩) (a₂ := ⟨k, p⟩) h
          exact hik (congrArg Sigma.fst h').symm
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h' := hinj (a₁ := ⟨k, (q.2, q.1)⟩) (a₂ := ⟨i, (p.2, p.1)⟩) hq
    exact hik (congrArg Sigma.fst h').symm
  · refine eq_univ_of_forall ?_
    rintro ⟨s | ⟨i, z, w⟩⟩
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, (w, z), rfl⟩)
  · ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨p, hp⟩⟩
      obtain ⟨u, -, rfl⟩ := (ofSolidTorus_eq_ofSpace_iff b i p.2 p.1 s).1 hp
      exact ⟨_, ⟨(p.2, u), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨(boundaryPoint q.2, q.1), hglue i q⟩⟩
  · ext x
    constructor
    · rintro ⟨⟨w, v⟩, hw, rfl⟩
      obtain ⟨u, rfl⟩ := SolidTorusUnion.exists_eq_boundaryPoint (w := w) hw
      exact ⟨b i (v, u), ⟨(v, u), rfl⟩, (hglue i (v, u)).symm⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨(boundaryPoint q.2, q.1), Circle.norm_coe _, hglue i q⟩
  · exact hglue i (1, u)

/-- The link with the relation `Manifold3.IsDehnFilling`, which gives the source's notion back:
when `S` is a 3-manifold and the maps `b i` are injective, onto pairwise disjoint components of
its boundary, the space `DehnFilling b` is obtained from `S` by Dehn filling along these tori
with the slopes `u ↦ b i (1, u)`. -/
theorem isDehnFilling [Finite ι] (hS : TopManifold.IsTopologicalManifold 3 S)
    (hb : ∀ i, Function.Injective (b i))
    (hcomp : ∀ i, ∃ x ∈ TopManifold.boundary 3 S,
      range (b i) = connectedComponentIn (TopManifold.boundary 3 S) x)
    (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    Manifold3.IsDehnFilling S (fun i => range (b i)) (fun i u => b i (1, u)) (DehnFilling b) :=
  haveI : T2Space S := hS.2.1
  ⟨hS, hcomp, ofSpace b, _, isDehnFillingGluing b hb hdisj⟩

end Pieces

/-! ### Filling the solid torus: `S² × S¹` and the 3-sphere

The solid torus `S¹ × D²` has one boundary torus. Filling it so that the meridian of the new
solid torus is glued to the meridian `{z} × ∂D²` of the old one gives `S² × S¹`; filling it so
that the meridian of the new solid torus is glued to the longitude `S¹ × {z}` of the old one
gives the 3-sphere. The two fillings are not homeomorphic: the curve that the new meridian is
glued to matters. -/

section SolidTorus

/-- The boundary torus of the solid torus `S¹ × D²`, parametrised so that the meridian of the
new solid torus is glued to the meridian `{z} × ∂D²` of the old one. -/
def meridianTorus : Unit → C(Circle × Circle, Circle × Metric.closedBall (0 : ℂ) 1) :=
  fun _ => ⟨fun p => (p.1, boundaryPoint p.2),
    continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)⟩

/-- The boundary torus of the solid torus `S¹ × D²`, parametrised so that the meridian of the
new solid torus is glued to the longitude `S¹ × {z}` of the old one. -/
def longitudeTorus : Unit → C(Circle × Circle, Circle × Metric.closedBall (0 : ℂ) 1) :=
  fun _ => ⟨fun p => (p.2, boundaryPoint p.1),
    continuous_snd.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _)⟩

/-- Example of the source's kind: filling the solid torus `S¹ × D²` along its boundary torus,
meridian to meridian, gives `S² × S¹`: each pair of discs `{z} × D²` makes a 2-sphere. -/
theorem nonempty_homeomorph_sphere_prod_circle :
    Nonempty (DehnFilling meridianTorus ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  Quot.nonempty_homeomorph_of_isQuotientMap SolidTorusUnion.isQuotientMap_toSphereProd
    SolidTorusUnion.toSphereProd_eq_iff

/-- Example of the source's kind: filling the solid torus `S¹ × D²` along its boundary torus,
meridian to longitude, gives the 3-sphere. -/
theorem nonempty_homeomorph_sphere : Nonempty (DehnFilling longitudeTorus ≃ₜ 𝕊³) :=
  Quot.nonempty_homeomorph_of_isQuotientMap SolidTorusUnion.isQuotientMap_toSphere
    SolidTorusUnion.toSphere_eq_iff

/-- The slope matters: the filling of the solid torus meridian to meridian is not the
3-sphere. -/
theorem isEmpty_homeomorph_meridianTorus_sphere : IsEmpty (DehnFilling meridianTorus ≃ₜ 𝕊³) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_prod_circle
  refine ⟨fun e' => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨Complex.hemisphere 1 ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact Circle.not_simplyConnectedSpace_prod (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (e.symm.trans e').toHomotopyEquiv.simplyConnectedSpace

/-- The slope matters: the filling of the solid torus meridian to longitude is not
`S² × S¹`. -/
theorem isEmpty_homeomorph_longitudeTorus_sphere_prod_circle :
    IsEmpty (DehnFilling longitudeTorus ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sphere
  refine ⟨fun e' => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨Complex.hemisphere 1 ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact Circle.not_simplyConnectedSpace_prod (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (e'.symm.trans e).toHomotopyEquiv.simplyConnectedSpace

end SolidTorus

/-! ### Invertible cabling spaces through the filling -/

section Cabling

open TopManifold Manifold3

/-- The source's notion back: a compact 3-manifold with toral boundary and simplicial volume zero,
whose filling along boundary tori other than `T`, parametrised by the maps `b i`, is `T × [0, 1]`,
is an invertible cabling space with distinguished torus `T`. -/
theorem isInvertibleCablingSpace {S : Type*} [TopologicalSpace S] [CompactSpace S] {ι : Type}
    [Finite ι] {b : ι → C(Circle × Circle, S)} {T : Set S} (hS : IsTopologicalManifold 3 S)
    (htori : ∀ x ∈ boundary 3 S,
      Nonempty (connectedComponentIn (boundary 3 S) x ≃ₜ Circle × Circle))
    (hT : ∃ x ∈ boundary 3 S, T = connectedComponentIn (boundary 3 S) x)
    (hv : ∃ μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 S)ᶜ, simplicialVolume μ = 0)
    (hb : ∀ i, Function.Injective (b i))
    (hcomp : ∀ i, ∃ x ∈ boundary 3 S, range (b i) = connectedComponentIn (boundary 3 S) x)
    (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hne : ∀ i, range (b i) ≠ T) (e : DehnFilling b ≃ₜ T × unitInterval) :
    IsInvertibleCablingSpace S T :=
  ⟨hS, inferInstance, htori, hT, hv, ι, inferInstance, _, _, hne,
    (isDehnFilling b hS hb hcomp hdisj).of_homeomorph_right e⟩

/-- Filling no boundary torus changes nothing. -/
def homeomorphOfIsEmpty {S ι : Type*} [TopologicalSpace S] [IsEmpty ι]
    (b : ι → C(Circle × Circle, S)) : DehnFilling b ≃ₜ S where
  toFun := Quot.lift (Sum.elim id fun q => isEmptyElim q.1) fun _ _ ⟨i, _⟩ => isEmptyElim i
  invFun := ofSpace b
  left_inv := by
    rintro ⟨s | ⟨i, p⟩⟩
    exacts [rfl, isEmptyElim i]
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ <|
    continuous_sum_dom.2 ⟨continuous_id, continuous_sigma fun i => isEmptyElim i⟩
  continuous_invFun := continuous_quot_mk.comp continuous_inl

open ThickenedTorusEnds in
/-- The thickened torus with one of its ends is an invertible cabling space through the filling
along no torus. -/
theorem isInvertibleCablingSpace_thickenedTorus {a : unitInterval} (ha : a = 0 ∨ a = 1) :
    IsInvertibleCablingSpace ((Circle × Circle) × unitInterval) {p | p.2 = a} := by
  have hbd := boundary_torus_prod_unitInterval
  refine isInvertibleCablingSpace (ι := Empty) (b := isEmptyElim)
    (isTopologicalManifold_torus.prod_one isTopologicalManifold_unitInterval)
    (fun x hx => ?_) ⟨((1, 1), a), by rw [hbd]; exact ha,
      (connectedComponentIn_boundary_thickenedTorus _ ha).symm⟩
    ThickenedTorusVolume.exists_rOrientation_simplicialVolume_eq_zero
    isEmptyElim isEmptyElim (fun i => isEmptyElim i) isEmptyElim
    ((homeomorphOfIsEmpty _).trans
      ((endHomeomorph a).prodCongr (Homeomorph.refl unitInterval)).symm)
  obtain ⟨q, c⟩ := x
  have hc := hx
  rw [hbd] at hc
  rw [connectedComponentIn_boundary_thickenedTorus q hc]
  exact ⟨endHomeomorph c⟩

end Cabling

end DehnFilling

end
