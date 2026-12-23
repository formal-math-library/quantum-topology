/-
Tests for framed links over a multicurve and for the points of a multicurve on the edges.
-/
import Canon.Export.Skein.FibreFramedLink.Sanity
import Canon.Lemmas.Links2.NormalCurve.FramingTwist
import Canon.Lemmas.Links2.NormalCurve.LongitudePoints
import Canon.Lemmas.Links2.NormalCurve.VerticalLift
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.NormalCurve.SubCurve
import Canon.Published2.NormalCurve.Projection
import Canon.Skein.VerticalFraming.Sanity
import Canon.Surface.IdealTriangulation.EdgeCoordinates
import Canon.Surface.IdealTriangulation.NormalPosition

/-!
# Tests for `Published2.NormalCurve.ProjectsTo` and `edgeNumber`

* Every multicurve is the projection of a framed link: of the link over it, at any heights, with its
  vertical framing (`Skein.FramedLink.IsVerticalFramingOf`).
* The empty link is the only one that projects to the empty multicurve.
* All links that project to one multicurve are isotopic. In the skein algebra their class is the
  product of the classes of the curves.
* A link with one more twist of its framing does not project to the same multicurve.
* A link of two components, one vertically above the other, projects to no multicurve.
* In normal position the numbers of points on the edges are the edge coordinates of the library.
* On the once-punctured torus, `n` parallels of the meridian have `n` points on the longitude and
  none on the meridian, and a small circle about a point of the longitude has two points on the
  longitude. -/

namespace Published2.NormalCurve.ProjectionSanity

open scoped Manifold ContDiff
open Set Skein

section Link

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Property. A link that runs over a multicurve, at any heights, and is endowed with its vertical
framing projects to this multicurve. -/
theorem projectsTo_of_isVerticalFramingOf {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem I γ)
    {h : Fin n → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hp : ∀ i, Function.Periodic (h i) 1)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hL : L.IsVerticalFramingOf (⋃ i, range fun t => (γ i t, h i t))) : ProjectsTo I L γ := by
  obtain ⟨r, hr, hset⟩ := VerticalFramingSanity.coe_eq_of_isVerticalFramingOf hL
  rw [← VerticalFramingSanity.bandSet_verticalBand_eq γ h hr] at hset
  have hb := isBandFamily_verticalBand (r := fun _ => r) (fun _ => hr) hγ.contMDiff hh hγ.periodic
    hp (fun i t h0 => hγ.velocity_ne_zero i t (by rw [h0]; rfl))
    (fun i j t t' e => .inl (hγ.eq_of_apply_eq i j t t' e)) hγ.isInteriorPoint
  exact ⟨hγ, _, isFibreFramedOver_verticalBand hγ.velocity_ne_zero hb hset, fun _ _ => rfl⟩

/-- Example. Every multicurve is the projection of a framed link: the link that stands over it with
the vertical framing. -/
theorem exists_projectsTo [T2Space S] [IsManifold I ∞ S] {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem I γ) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), ProjectsTo I L γ :=
  ⟨⟨_, n, _, hγ.isBandFamily_verticalBand, rfl⟩, hγ, _, isFibreFramedOver_verticalBand
    hγ.velocity_ne_zero hγ.isBandFamily_verticalBand rfl, fun _ _ => rfl⟩

/-- Property. A link that projects to a multicurve is isotopic to the union of the vertical annuli
over its curves, at the heights from `-1` to `1`. -/
theorem isotopicB_prod_of_projectsTo [T2Space S] [IsManifold I ∞ S] {n : ℕ} {γ : Fin n → ℝ → S}
    {L V : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : ProjectsTo I L γ)
    (hV : (V : Set (S × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1) 1) : L.IsotopicB V := by
  obtain ⟨hγ, b, hb, hbγ⟩ := h
  obtain ⟨L₁, hL₁, hLL₁⟩ := Export.FibreFramedLinkSanity.exists_isVerticalFramingOf_isotopicB hb
  obtain ⟨r, hr, hset⟩ := VerticalFramingSanity.coe_eq_of_isVerticalFramingOf hL₁
  refine hLL₁.trans _ _ _ (FramedLink.BandIsotopic.isotopic ?_)
  set g : Fin n → ℝ → ℝ := fun i t => (b i (t, 0)).2
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => contMDiff_iff_contDiff.1
    (contMDiff_snd.comp ((hb.2.1.1 i).comp (contMDiff_iff_contDiff.2
      (contDiff_id.prodMk contDiff_const))))
  have hgp : ∀ i, Function.Periodic (g i) 1 := fun i t => congrArg Prod.snd (hb.2.1.2.1 i t 0)
  have hcore : ∀ i t, b i (t, 0) = (γ i t, g i t) := fun i t => Prod.ext (hbγ i t) rfl
  simp only [hcore] at hset
  rw [← VerticalFramingSanity.bandSet_verticalBand_eq γ g hr] at hset
  -- the heights of the curves are moved to zero and those of the bands to one
  refine ⟨n, fun u i => verticalBand (γ i) (fun t => (1 - u) * g i t) ((1 - u) * r + u),
    fun i => ?_, fun u hu => ?_, by simpa using hset, ?_⟩
  · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => γ i q.2)
      ((hγ.contMDiff i).comp (contMDiff_iff_contDiff.2 contDiff_snd))
      (h := fun q => (1 - q.1) * g i q.2)
      ((contDiff_const.sub contDiff_fst).mul ((hg i).comp contDiff_snd))
      (r := fun u => (1 - u) * r + u) (by fun_prop)
  · have hpos : 0 < (1 - u) * r + u := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hr
      · have := mul_nonneg (sub_nonneg.2 hu.2) hr.le
        linarith
    exact isBandFamily_verticalBand (r := fun _ => (1 - u) * r + u) (fun _ => hpos) hγ.contMDiff
      (fun i => contDiff_const.mul (hg i)) hγ.periodic (fun i t => by simp only [hgp i t])
      (fun i t h0 => hγ.velocity_ne_zero i t (by rw [h0]; rfl))
      (fun i j t t' e => .inl (hγ.eq_of_apply_eq i j t t' e)) hγ.isInteriorPoint
  · have := bandSet_verticalBand_const_const γ 0 one_pos
    simp only [zero_sub, zero_add] at this
    simp only [sub_self, zero_mul, zero_add]
    rw [hV, this]

/-- The vertical annuli over a multicurve, at the heights from `-1` to `1`, are a framed link. -/
private theorem exists_coe_eq_prod [T2Space S] [IsManifold I ∞ S] {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem I γ) : ∃ V : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (V : Set (S × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1) 1 :=
  exists_framedLink_iUnion_range_prod_Icc hγ.contMDiff hγ.periodic
    (fun i t h0 => hγ.velocity_ne_zero i t (by rw [h0]; rfl)) hγ.eq_of_apply_eq hγ.isInteriorPoint
    (by norm_num)

/-- Property. All links that project to one multicurve are isotopic. -/
theorem isotopicB_of_projectsTo [T2Space S] [IsManifold I ∞ S] {n : ℕ} {γ : Fin n → ℝ → S}
    {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : ProjectsTo I L γ) (h' : ProjectsTo I L' γ) :
    L.IsotopicB L' := by
  obtain ⟨V, hV⟩ := exists_coe_eq_prod h.1
  exact (isotopicB_prod_of_projectsTo h hV).trans _ _ _ (isotopicB_prod_of_projectsTo h' hV).symm

/-- Value. In the skein algebra of the surface, the class of a link that projects to a multicurve is
the product of the classes of its curves. -/
theorem mk_eq_prod_of_projectsTo [FiniteDimensional ℝ E'] [T2Space S] [IsManifold I ∞ S] {n : ℕ}
    {γ : Fin n → ℝ → S} {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : ProjectsTo I L γ)
    (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      (List.ofFn fun i => (curveClass o R A (range (γ i)) : SkeinAlgebra o R A)).prod := by
  obtain ⟨V, hV⟩ := exists_coe_eq_prod h.1
  rw [SkeinModule.mk_eq_of_isotopic _ R A (isotopicB_prod_of_projectsTo h hV),
    ← curveClass_eq_mk_of_coe_eq o R A hV]
  exact curveClass_iUnion_range o R A h.1.contMDiff h.1.periodic
    (fun i t h0 => h.1.velocity_ne_zero i t (by rw [h0]; rfl)) h.1.eq_of_apply_eq h.1.isInteriorPoint

/-- Non-example. A link with one more full twist of its framing than a link that projects to a
multicurve does not project to it, although it may have the same central curves. -/
theorem not_projectsTo_of_isFramingTwist {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {n : ℕ} {γ : Fin n → ℝ → F}
    {L L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : ProjectsTo (𝓡∂ 2) L γ)
    (ht : IsFramingTwist (thickenedOrientation o) L L') : ¬ ProjectsTo (𝓡∂ 2) L' γ := fun h' =>
  not_isotopicB_of_isFramingTwist o ht (isotopicB_of_projectsTo h h')

/-- Property. The multicurve lies in the projection of the link. -/
theorem mem_image_fst {n : ℕ} {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {γ : Fin n → ℝ → S}
    (h : ProjectsTo I L γ) (i : Fin n) (t : ℝ) : γ i t ∈ Prod.fst '' (L : Set (S × ℝ)) := by
  obtain ⟨-, b, ⟨-, -, hL, -⟩, hb⟩ := h
  exact ⟨b i (t, 0), hL ▸ ⟨i, t, 0, by simp, rfl⟩, hb i t⟩

/-- Value. A link projects to the empty multicurve exactly when it is empty. -/
theorem projectsTo_zero_iff {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {γ : Fin 0 → ℝ → S} :
    ProjectsTo I L γ ↔ (L : Set (S × ℝ)) = ∅ := by
  have hempty : ∀ b : Fin 0 → ℝ × ℝ → S × ℝ, bandSet b = ∅ := fun b =>
    eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  constructor
  · rintro ⟨-, b, ⟨-, -, hL, -⟩, -⟩
    rw [hL, hempty]
  · intro hL
    exact ⟨⟨inferInstance, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0, ⟨contMDiff_fst, ⟨fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, by rw [hL, hempty], fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0⟩

/-- Non-example. A link with two components that stand over the same simple closed curve, one above
the other, projects to no multicurve. -/
theorem not_projectsTo_stack [T2Space S] {γ : Unit → ℝ → S} (hγ : IsCurveSystem I γ)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hL : (L : Set (S × ℝ)) = range (γ ()) ×ˢ (Icc (-1) 1 ∪ Icc 2 4)) {n : ℕ}
    (γ' : Fin n → ℝ → S) : ¬ ProjectsTo I L γ' := by
  intro h
  have hr : ∀ i, range (γ () ) ⊆ range (γ' i) := fun i =>
    Surface.range_subset_of_range_subset_of_periodic (hγ.contMDiff ()).continuous
      (h.1.contMDiff i).continuous (hγ.periodic ()) (h.1.periodic i)
      (fun t t' h => (hγ.eq_of_apply_eq () () t t' h).2)
      (fun t t' h' => (h.1.eq_of_apply_eq i i t t' h').2) (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨p, hp, hpt⟩ := mem_image_fst h i t
        rw [hL] at hp
        exact hpt ▸ hp.1)
  obtain ⟨-, b, ⟨-, hb, hLb, -⟩, -⟩ := id h
  rw [hL] at hLb
  obtain ⟨i, s, t, ht, hi⟩ : (γ () 0, (0 : ℝ)) ∈ bandSet b :=
    hLb ▸ ⟨mem_range_self _, Or.inl ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨j, s', t', ht', hj⟩ : (γ () 0, (3 : ℝ)) ∈ bandSet b :=
    hLb ▸ ⟨mem_range_self _, Or.inr ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨u, hu⟩ := hr i (mem_range_self 0)
  obtain ⟨v, hv⟩ := hr j (mem_range_self 0)
  obtain rfl := (h.1.eq_of_apply_eq i j u v (hu.trans hv.symm)).1
  have hpre : IsPreconnected ((fun p : ℝ × ℝ => (b i p).2) '' (univ ×ˢ Icc (-1) 1)) :=
    (isPreconnected_univ.prod isPreconnected_Icc).image _
      (continuous_snd.comp (hb.1 i).continuous).continuousOn
  have hmem := hpre.ordConnected.out (x := 0) (y := 3)
    ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, congrArg Prod.snd hi⟩
    ⟨(s', t'), ⟨mem_univ _, abs_le.1 ht'⟩, congrArg Prod.snd hj⟩
    (show (3 / 2 : ℝ) ∈ Icc 0 3 by constructor <;> norm_num)
  obtain ⟨⟨x, y⟩, ⟨-, hy⟩, hxy⟩ := hmem
  have hx : b i (x, y) ∈ range (γ ()) ×ˢ (Icc (-1) 1 ∪ Icc 2 4) := hLb ▸ ⟨i, x, y, abs_le.2 hy, rfl⟩
  have hxy' : (b i (x, y)).2 = 3 / 2 := hxy
  rcases hx.2 with h1 | h1
  · rw [hxy'] at h1
    exact absurd h1.2 (by norm_num)
  · rw [hxy'] at h1
    exact absurd h1.1 (by norm_num)

end Link

section Edge

open Surface

variable {S : Type*} [TopologicalSpace S] {F E ι : Type*}

/-- Property. If the multicurve is in normal position, its numbers of points on the edges are its
edge coordinates. -/
theorem edgeNumber_eq_edgeCoordinates {T : IdealTriangulation S F E} {γ : ι → ℝ → S}
    (h : T.IsNormalPosition (⋃ i, range (γ i))) :
    edgeNumber T γ = T.edgeCoordinates (⋃ i, range (γ i)) := by
  funext e
  rw [edgeNumber, inter_comm, h.2 e, geometricIntersection_comm]
  rfl

/-- Value. On the once-punctured torus finitely many parallels of the meridian have as many points
on the longitude. -/
theorem edgeNumber_level {c : ι → Ioo (0 : ℝ) 1} (hc : Function.Injective c) :
    edgeNumber IdealTriangulation.puncturedTorus (fun i => level (c i)) 1 = ENat.card ι :=
  encard_level_inter hc

/-- Value. The parallels of the meridian have no points on the meridian. -/
theorem edgeNumber_level_zero (c : ι → Ioo (0 : ℝ) 1) :
    edgeNumber IdealTriangulation.puncturedTorus (fun i => level (c i)) 0 = 0 := by
  refine encard_eq_zero.2 (eq_empty_of_forall_notMem ?_)
  rintro x ⟨hx, hx'⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx'
  rw [IdealTriangulation.puncturedTorus_edgeSet_zero] at hx
  exact exp_ne_one (c i) hx

/-- Value. A small circle about a point of the longitude has two points on the longitude. -/
theorem edgeNumber_smallCircle : edgeNumber IdealTriangulation.puncturedTorus
    (fun _ : Unit => smallCircle 0 ⟨1 / 2, by norm_num⟩) 1 = 2 := by
  rw [edgeNumber, iUnion_const]
  exact encard_smallCircle_inter

end Edge

end Published2.NormalCurve.ProjectionSanity
