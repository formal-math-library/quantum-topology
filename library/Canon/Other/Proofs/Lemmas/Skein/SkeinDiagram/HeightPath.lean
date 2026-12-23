import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Collar
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Motion
import Canon.Other.Proofs.Lemmas.Skein.SkeinStack
import Canon.Other.Proofs.Lemmas.Skein.VerticalSegment

/-!
# Diagrams moved along paths of maps of the surface

A family of injective immersions of a surface and a path of parameters give a map of the thickened
surface that keeps the heights: at each height the member of the family at that time. If the path
stands still near the faces this map carries a diagram to a diagram between the moved objects.
Paths with the same ends give isotopic images, and a stack is carried along a concatenated path to
the stack of the images.

## Main definitions

* `Canon.SkeinObject.IsMovedTo`: an object carried to another by a map of the surface.
* `Canon.heightMap`: the map of the thickened surface given by a family and a path.
* `Canon.SkeinDiagram.moved`: the image of a diagram along a path.

## Main results

* `Canon.SkeinDiagram.isIsotopic_moved`: paths with the same ends give isotopic images.
* `Canon.SkeinDiagram.IsStack.moved`: the image of a stack is the stack of the images.
* `Canon.SkeinDiagram.IsVerticalLines.moved`: along a constant path lines stay vertical lines.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The map carries the framed points of `X`, with their colours and directions, to those of `X'`
up to their numbering. -/
def SkeinObject.IsMovedTo (f : S → S) (X X' : SkeinObject V I S) : Prop :=
  ∃ e : Fin X.size ≃ Fin X'.size, ∀ i, X'.point (e i) = tangentMap I I f (X.point i) ∧
    X'.colour (e i) = X.colour i ∧ X'.upward (e i) = X.upward i

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The identity moves an object to itself. -/
lemma SkeinObject.isMovedTo_id (X : SkeinObject V I S) : SkeinObject.IsMovedTo id X X :=
  ⟨Equiv.refl _, fun i => ⟨by rw [tangentMap_id]; rfl, rfl, rfl⟩⟩

/-- A smooth family of injective immersions of a surface. -/
structure IsImmersionFamily (M : Q → S → S) : Prop where
  smooth : ContMDiff (𝓘(ℝ, Q).prod I) I ∞ fun p : Q × S => M p.1 p.2
  injective : ∀ q, Injective (M q)
  immersion : ∀ q x, Injective (mfderiv I I (M q) x)

/-- A smooth path that stands at `q₀` near height `0` and below, and at `q₁` near height `1` and
above. -/
structure IsHeightPath (a : ℝ → Q) (q₀ q₁ : Q) : Prop where
  smooth : ContDiff ℝ ∞ a
  ends : ∃ η, 0 < η ∧ (∀ h ≤ η, a h = q₀) ∧ ∀ h, 1 - η ≤ h → a h = q₁

/-- The map of the thickened surface that is, at each height, the member of the family at the
time given by the path. -/
def heightMap (M : Q → S → S) (a : ℝ → Q) (z : S × ℝ) : S × ℝ := (M (a z.2) z.1, z.2)

/-- The path that runs through `a` on the lower and `b` on the upper half, translated to join. -/
def pathConcat (a b : ℝ → Q) (h : ℝ) : Q := a (2 * h) + (b (2 * h - 1) - b 0)

variable {M : Q → S → S} {a b : ℝ → Q} {q₀ q₁ q₂ : Q}

/-- A constant path. -/
lemma isHeightPath_const (q : Q) : IsHeightPath (fun _ => q) q q :=
  ⟨contDiff_const, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The concatenation of two paths is a path. -/
lemma IsHeightPath.concat (ha : IsHeightPath a q₀ q₁) (hb : IsHeightPath b q₁ q₂) :
    IsHeightPath (pathConcat a b) q₀ q₂ := by
  obtain ⟨η, h0, ha0, ha1⟩ := ha.ends
  obtain ⟨η', h0', hb0, hb1⟩ := hb.ends
  refine ⟨?_, min η η' / 2 ⊓ 1 / 4, ?_, fun h hh => ?_, fun h hh => ?_⟩
  · exact (ha.smooth.comp (contDiff_const.mul contDiff_id)).add
      ((hb.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub contDiff_const)
  · exact lt_inf_iff.2 ⟨half_pos (lt_min h0 h0'), by norm_num⟩
  · have h2 := hh.trans inf_le_left
    have h4 := hh.trans inf_le_right
    rw [pathConcat, hb0 (2 * h - 1) (by linarith), hb0 0 h0'.le,
      ha0 (2 * h) (by linarith [min_le_left η η'])]
    simp
  · have h2 : min η η' / 2 ⊓ 1 / 4 ≤ min η η' / 2 := inf_le_left
    have h4 : min η η' / 2 ⊓ 1 / 4 ≤ 1 / 4 := inf_le_right
    rw [pathConcat, hb1 (2 * h - 1) (by linarith [min_le_right η η']),
      hb0 0 h0'.le, ha1 (2 * h) (by linarith)]
    abel

/-- A time between two paths with the same ends is a path with these ends. -/
lemma IsHeightPath.lineMap (ha : IsHeightPath a q₀ q₁) (hb : IsHeightPath b q₀ q₁) (s : ℝ) :
    IsHeightPath (fun h => a h + s • (b h - a h)) q₀ q₁ := by
  obtain ⟨η, h0, ha0, ha1⟩ := ha.ends
  obtain ⟨η', h0', hb0, hb1⟩ := hb.ends
  refine ⟨ha.smooth.add ((hb.smooth.sub ha.smooth).const_smul s), min η η', lt_min h0 h0',
    fun h hh => ?_, fun h hh => ?_⟩
  · simp [ha0 h (hh.trans (min_le_left _ _)), hb0 h (hh.trans (min_le_right _ _))]
  · simp [ha1 h (by linarith [min_le_left η η']), hb1 h (by linarith [min_le_right η η'])]

section Map

omit [TopologicalSpace S] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- The map keeps the heights. -/
lemma heightMap_snd (z : S × ℝ) : (heightMap M a z).2 = z.2 := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The map of a smooth family and a smooth path is smooth. -/
lemma contMDiff_heightMap (hM : IsImmersionFamily (I := I) M) (ha : ContDiff ℝ ∞ a) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (heightMap M a) :=
  (hM.smooth.comp ((ha.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The map is injective. -/
lemma injective_heightMap (hM : IsImmersionFamily (I := I) M) : Injective (heightMap M a) := by
  intro x y h
  have h2 : x.2 = y.2 := (congrArg Prod.snd h :)
  have h1 : M (a x.2) x.1 = M (a y.2) y.1 := (congrArg Prod.fst h :)
  rw [h2] at h1
  exact Prod.ext (hM.injective _ h1) h2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The map is an immersion. -/
lemma injective_mfderiv_heightMap (hM : IsImmersionFamily (I := I) M) (ha : ContDiff ℝ ∞ a)
    (z : S × ℝ) :
    Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (heightMap M a) z) := by
  set f : S × ℝ → S := fun w => M (a w.2) w.1 with hf
  have hfd : MDifferentiableAt (I.prod 𝓘(ℝ)) I f z :=
    (hM.smooth.comp ((ha.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).mdifferentiableAt
      (by simp)
  rw [show heightMap M a = fun w => (f w, w.2) from rfl,
    (hfd.hasMFDerivAt.prodMk (hasMFDerivAt_snd z)).mfderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h2 : v.2 = 0 := (congrArg Prod.snd hv :)
  have h1 : mfderiv (I.prod 𝓘(ℝ)) I f z v = 0 := (congrArg Prod.fst hv :)
  rw [mfderiv_prod_eq_add_apply hfd, h2] at h1
  erw [map_zero, add_zero] at h1
  exact Prod.ext ((injective_iff_map_eq_zero _).1 (hM.immersion (a z.2) z.1) _ h1) h2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Where the path stands still the differential of the map is that of the member. -/
lemma tangentMap_heightMap (hM : IsImmersionFamily (I := I) M) {q : Q} {x : S} {h : ℝ}
    (ha : a =ᶠ[𝓝 h] fun _ => q) (v : E) (r : ℝ) :
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (heightMap M a) ⟨(x, h), (v, r)⟩ =
      (⟨(M q x, h), ((mfderiv I I (M q) x v : E), r)⟩ :
        TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)) := by
  have he : heightMap M a =ᶠ[𝓝 (x, h)] Prod.map (M q) id := by
    filter_upwards [continuous_snd.continuousAt.eventually (ha : ∀ᶠ t in 𝓝 h, a t = q)] with z hz
    exact Prod.ext (by simp only [heightMap, Prod.map, hz]) rfl
  have hq : MDifferentiableAt I I (M q) x :=
    (hM.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
  show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (heightMap M a) (x, h) (v, r) = _
  rw [he.mfderiv_eq,
    (hq.hasMFDerivAt.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ)) h)).mfderiv, mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Over heights at which the path stands still the map moves a column to the moved column. -/
lemma SkeinObject.IsMovedTo.column_map {X X' : SkeinObject V I S} {q : Q}
    (hM : IsImmersionFamily (I := I) M) (hX : SkeinObject.IsMovedTo (M q) X X') {J : Set ℝ}
    (ha : ∀ h ∈ J, a =ᶠ[𝓝 h] fun _ => q) :
    (X.column Coupon J).map (heightMap M a) = X'.column Coupon J := by
  obtain ⟨e, he⟩ := hX
  have key : ∀ i, ∀ h ∈ J, ∀ r : ℝ,
      ((tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (heightMap M a)
          ⟨((X.point i).proj, h), ((X.point i).2, (0 : ℝ))⟩,
        tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (heightMap M a)
          ⟨((X.point i).proj, h), ((0 : E), if X.upward i then r else -r)⟩, X.colour i) :
          RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) =
        (⟨((X'.point (e i)).proj, h), ((X'.point (e i)).2, (0 : ℝ))⟩,
          ⟨((X'.point (e i)).proj, h), ((0 : E), if X'.upward (e i) then r else -r)⟩,
          X'.colour (e i)) := by
    intro i h hh r
    refine Prod.ext ((tangentMap_heightMap hM (ha h hh) (X.point i).2 0).trans ?_)
      (Prod.ext ((tangentMap_heightMap hM (ha h hh) 0 _).trans ?_) (he i).2.1.symm)
    · rw [(he i).1]
      rfl
    · rw [(he i).1, (he i).2.2]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext (map_zero _) rfl))
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨i, h, hh, r, hr, rfl⟩, rfl⟩
    exact ⟨e i, h, hh, r, hr, key i h hh r⟩
  · rintro ⟨j, h, hh, r, hr, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨_, ⟨i, h, hh, r, hr, rfl⟩, key i h hh r⟩

end Map

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y Z X' Y' Z' : SkeinObject V I S}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A map along a path moves the lines near the faces as the members at the ends of the path. -/
lemma IsHeightPath.mapsEnds (hM : IsImmersionFamily (I := I) M) (ha : IsHeightPath a q₀ q₁)
    (hX : SkeinObject.IsMovedTo (M q₀) X X') (hY : SkeinObject.IsMovedTo (M q₁) Y Y') :
    SkeinObject.MapsEnds (heightMap M a) X Y X' Y' := by
  obtain ⟨η, h0, ha0, ha1⟩ := ha.ends
  refine ⟨η / 2, half_pos h0, fun J hJ => hX.column_map hM fun h hh => ?_,
    fun J hJ => hY.column_map hM fun h hh => ?_⟩
  · exact eventually_of_mem (Iio_mem_nhds (by linarith [(hJ hh).2])) fun t ht => ha0 t (le_of_lt ht)
  · exact eventually_of_mem (Ioi_mem_nhds (by linarith [(hJ hh).1])) fun t ht => ha1 t (le_of_lt ht)

namespace SkeinDiagram

/-- The image of a diagram along a path of maps of the surface. -/
def moved (T : SkeinDiagram X Y) (hM : IsImmersionFamily (I := I) M) (ha : IsHeightPath a q₀ q₁)
    (hX : SkeinObject.IsMovedTo (M q₀) X X') (hY : SkeinObject.IsMovedTo (M q₁) Y Y') :
    SkeinDiagram X' Y' :=
  T.mapTo (contMDiff_heightMap hM ha.smooth) (injective_heightMap hM)
    (injective_mfderiv_heightMap hM ha.smooth) heightMap_snd (ha.mapsEnds hM hX hY)

omit [FiniteDimensional ℝ E] in
/-- Two families that give the same map give the same image. -/
lemma moved_congr {Q' : Type*} [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {M' : Q' → S → S}
    {a' : ℝ → Q'} {q₀' q₁' : Q'} (T : SkeinDiagram X Y) (hM : IsImmersionFamily (I := I) M)
    (ha : IsHeightPath a q₀ q₁) (hX : SkeinObject.IsMovedTo (M q₀) X X')
    (hY : SkeinObject.IsMovedTo (M q₁) Y Y') (hM' : IsImmersionFamily (I := I) M')
    (ha' : IsHeightPath a' q₀' q₁') (hX' : SkeinObject.IsMovedTo (M' q₀') X X')
    (hY' : SkeinObject.IsMovedTo (M' q₁') Y Y') (h : ∀ t, M (a t) = M' (a' t)) :
    T.moved hM ha hX hY = T.moved hM' ha' hX' hY' := by
  have e : heightMap M a = heightMap M' a' := funext fun z => by simp only [heightMap, h]
  simp only [moved, e]

omit [FiniteDimensional ℝ E] in
/-- The images along two paths with the same ends are isotopic. -/
theorem isIsotopic_moved (T : SkeinDiagram X Y) (hM : IsImmersionFamily (I := I) M)
    (ha : IsHeightPath a q₀ q₁) (hb : IsHeightPath b q₀ q₁)
    (hX : SkeinObject.IsMovedTo (M q₀) X X') (hY : SkeinObject.IsMovedTo (M q₁) Y Y') :
    (T.moved hM ha hX hY).IsIsotopic (T.moved hM hb hX hY) := by
  have h := T.isIsotopic_mapTo (g := fun s => heightMap M fun h => a h + s • (b h - a h))
    (X' := X') (Y' := Y') ?_ (fun s => injective_heightMap hM)
    (fun s => injective_mfderiv_heightMap hM (ha.lineMap hb s).smooth) (fun s => heightMap_snd)
    fun s => (ha.lineMap hb s).mapsEnds hM hX hY
  · rw [T.moved_congr hM ha hX hY hM (ha.lineMap hb 0) hX hY (by simp),
      T.moved_congr hM hb hX hY hM (ha.lineMap hb 1) hX hY (by simp)]
    exact h
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.2 + p.1 • (b p.2 - a p.2) :=
      (ha.smooth.comp contDiff_snd).add (contDiff_fst.smul
        ((hb.smooth.comp contDiff_snd).sub (ha.smooth.comp contDiff_snd)))
    exact (hM.smooth.comp ((hc.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))).prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)

omit [FiniteDimensional ℝ E] in
/-- Isotopic diagrams have isotopic images. -/
theorem IsIsotopic.moved {T T' : SkeinDiagram X Y} (h : T.IsIsotopic T')
    (hM : IsImmersionFamily (I := I) M) (ha : IsHeightPath a q₀ q₁)
    (hX : SkeinObject.IsMovedTo (M q₀) X X') (hY : SkeinObject.IsMovedTo (M q₁) Y Y') :
    (T.moved hM ha hX hY).IsIsotopic (T'.moved hM ha hX hY) :=
  h.mapTo _ _ _ _ _

omit [FiniteDimensional ℝ E] in
/-- The picture of the image. -/
lemma picture_moved (T : SkeinDiagram X Y) (hM : IsImmersionFamily (I := I) M)
    (ha : IsHeightPath a q₀ q₁) (hX : SkeinObject.IsMovedTo (M q₀) X X')
    (hY : SkeinObject.IsMovedTo (M q₁) Y Y') :
    (T.moved hM ha hX hY).picture = T.picture.map (heightMap M a) :=
  T.graph.ofGraph_map (contMDiff_heightMap hM ha.smooth) (injective_heightMap hM)
    (injective_mfderiv_heightMap hM ha.smooth)

omit [FiniteDimensional ℝ E] in
/-- The points of a diagram lie at heights in the unit interval. -/
lemma height_mem_points (T : SkeinDiagram X Y) {z : S × ℝ} (hz : z ∈ T.picture.points) :
    z.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨η, hη⟩ := T.collar
  have hη' : T.IsCollarWidth η := hη
  rcases hz with ⟨_, ⟨e, t, ht, r, -, rfl⟩, rfl⟩ | hz
  · exact hη'.height_mem e ht
  · obtain ⟨_, ⟨c, rfl⟩, p, rfl⟩ := mem_iUnion₂.1 hz
    have h := hη'.coupon_mem c p.2
    exact ⟨(hη'.1.trans h.1).le, by linarith [h.2, hη'.1]⟩

omit [FiniteDimensional ℝ E] in
/-- Maps that agree near the heights of a diagram move its picture alike. -/
lemma picture_map_congr {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    (T : SkeinDiagram X Y) {f g : S × ℝ → N} {U : Set ℝ} (hU : IsOpen U)
    (hI : Icc (0 : ℝ) 1 ⊆ U) (h : EqOn f g {z | z.2 ∈ U}) :
    T.picture.map f =
      (T.picture.map g : RibbonPicture V (CouponColour V) J N) := by
  have ht : ∀ v : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ), v.proj.2 ∈ U →
      tangentMap (I.prod 𝓘(ℝ)) J f v =
        tangentMap (I.prod 𝓘(ℝ)) J g v := by
    intro v hv
    have he : f =ᶠ[𝓝 v.proj] g :=
      eventually_of_mem ((hU.preimage continuous_snd).mem_nhds hv) h
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    show mfderiv (I.prod 𝓘(ℝ)) J f v.proj v.2 =
      mfderiv (I.prod 𝓘(ℝ)) J g v.proj v.2
    rw [he.mfderiv_eq]
    rfl
  refine Prod.ext (image_congr fun d hd => ?_) (image_congr fun c hc => ?_)
  · have hd' : d.framed.proj.2 ∈ U := hI (T.height_mem_points (.inl ⟨d, hd, rfl⟩))
    refine Prod.ext (ht _ hd') (Prod.ext (ht _ ?_) rfl)
    obtain ⟨e, t, -, r, -, rfl⟩ := hd
    cases e <;> exact hd'
  · refine Prod.ext (funext fun p => h ?_) rfl
    exact hI (T.height_mem_points (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩)))

omit [FiniteDimensional ℝ E] in
/-- Along a concatenated path the image of a stack is the stack of the images. -/
theorem IsStack.moved {T : SkeinDiagram X Y} {T' : SkeinDiagram Y Z} {U : SkeinDiagram X Z}
    (h : T.IsStack T' U) (hM : IsImmersionFamily (I := I) M) (ha : IsHeightPath a q₀ q₁)
    (hb : IsHeightPath b q₁ q₂) (hX : SkeinObject.IsMovedTo (M q₀) X X')
    (hY : SkeinObject.IsMovedTo (M q₁) Y Y') (hZ : SkeinObject.IsMovedTo (M q₂) Z Z') :
    (T.moved hM ha hX hY).IsStack (T'.moved hM hb hY hZ)
      (U.moved hM (ha.concat hb) hX hZ) := by
  obtain ⟨η, h0, -, ha1⟩ := ha.ends
  obtain ⟨η', h0', hb0, -⟩ := hb.ends
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      MDifferentiable (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (fun z : S × ℝ => (z.1, f z.2)) :=
    fun hf => (contMDiff_fst.prodMk (hf.contMDiff.comp contMDiff_snd)).mdifferentiable (by simp)
  have hc := (contMDiff_heightMap hM (ha.concat hb).smooth).mdifferentiable (by simp)
  have hga := (contMDiff_heightMap hM ha.smooth).mdifferentiable (by simp)
  have hgb := (contMDiff_heightMap hM hb.smooth).mdifferentiable (by simp)
  have hhalf := hd (f := fun t : ℝ => t / 2) (contDiff_id.div_const (2 : ℝ))
  have hup := hd (f := fun t : ℝ => (t + 1) / 2)
    ((contDiff_id.add (contDiff_const (c := (1 : ℝ)))).div_const (2 : ℝ))
  unfold IsStack at h ⊢
  rw [picture_moved, picture_moved, picture_moved, h, RibbonPicture.map_union,
    RibbonPicture.map_map _ hhalf hc, RibbonPicture.map_map _ hup hc,
    RibbonPicture.map_map _ hga hhalf, RibbonPicture.map_map _ hgb hup]
  refine congrArg₂ RibbonPicture.union
    (T.picture_map_congr (isOpen_Iio (a := 1 + η')) (fun t ht => ?_) fun z hz => ?_)
    (T'.picture_map_congr (isOpen_Ioi (a := -η)) (fun t ht => ?_) fun z hz => ?_)
  · show t < 1 + η'
    linarith [ht.2]
  · have hz' : z.2 < 1 + η' := hz
    show (M (pathConcat a b (z.2 / 2)) z.1, z.2 / 2) = (M (a z.2) z.1, z.2 / 2)
    rw [pathConcat, mul_div_cancel₀ _ two_ne_zero, hb0 (z.2 - 1) (by linarith), hb0 0 h0'.le]
    simp
  · show -η < t
    linarith [ht.1]
  · have hz' : -η < z.2 := hz
    show (M (pathConcat a b ((z.2 + 1) / 2)) z.1, (z.2 + 1) / 2) =
      (M (b z.2) z.1, (z.2 + 1) / 2)
    rw [pathConcat, mul_div_cancel₀ _ two_ne_zero, ha1 (z.2 + 1) (by linarith),
      add_sub_cancel_right, hb0 0 h0'.le]
    simp

omit [FiniteDimensional ℝ E] in
/-- Along a constant path vertical lines stay vertical lines. -/
theorem IsVerticalLines.moved {T : SkeinDiagram X X} (h : T.IsVerticalLines)
    (hM : IsImmersionFamily (I := I) M) {q : Q} (hX : SkeinObject.IsMovedTo (M q) X X') :
    (T.moved hM (isHeightPath_const q) hX hX).IsVerticalLines := by
  unfold IsVerticalLines at h ⊢
  rw [picture_moved, h]
  exact hX.column_map hM fun _ _ => Eventually.of_forall fun _ => rfl

/-- The diagram of the vertical lines over the points of an object. -/
def lines (X : SkeinObject V I S) : SkeinDiagram X X where
  graph := VerticalSegment.lines X.point X.injective_proj X.framing_ne_zero X.colour X.upward
  free_end i b e _ := by
    show (if X.upward i then (0 : ℝ) else 1) +
        (if X.upward i then (1 : ℝ) else -1) * ((b : ℕ) : ℝ) = 0 ∨
      (if X.upward i then (0 : ℝ) else 1) +
        (if X.upward i then (1 : ℝ) else -1) * ((b : ℕ) : ℝ) = 1
    fin_cases b <;> cases X.upward i <;> simp
  collar := by
    refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    rw [VerticalSegment.picture_lines]
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
    · rintro ⟨⟨i, h, hh, r, hr, rfl⟩, hn⟩
      have hn' : h ∉ Ioo (1 / 4 : ℝ) (1 - 1 / 4) := hn
      rcases le_or_gt h (1 / 4) with hl | hl
      · exact .inl ⟨i, h, ⟨hh.1, hl⟩, r, hr, rfl⟩
      · exact .inr ⟨i, h, ⟨not_lt.1 fun hlt => hn' ⟨hl, hlt⟩, hh.2⟩, r, hr, rfl⟩
    · rintro (⟨i, h, hh, r, hr, rfl⟩ | ⟨i, h, hh, r, hr, rfl⟩) <;>
        exact ⟨⟨i, h, ⟨by linarith [hh.1], by linarith [hh.2]⟩, r, hr, rfl⟩,
          fun hm => by linarith [hh.1, hh.2, (hm : h ∈ Ioo (1 / 4 : ℝ) (1 - 1 / 4)).1,
            (hm : h ∈ Ioo (1 / 4 : ℝ) (1 - 1 / 4)).2]⟩
    · exact (Set.ext fun c => ⟨fun hc => hc.1.elim, fun hc => hc.elim id id |>.elim⟩)

omit [FiniteDimensional ℝ E] in
/-- The diagram of vertical lines consists of vertical lines. -/
lemma isVerticalLines_lines (X : SkeinObject V I S) : (lines X).IsVerticalLines :=
  VerticalSegment.picture_lines X.point X.injective_proj X.framing_ne_zero X.colour X.upward

omit [FiniteDimensional ℝ E] in
/-- Vertical lines stacked on vertical lines are vertical lines. -/
lemma isStack_lines (X : SkeinObject V I S) : (lines X).IsStack (lines X) (lines X) := by
  unfold IsStack
  have h : (lines X).picture = X.column (CouponColour V) (Icc 0 1) := isVerticalLines_lines X
  rw [h]
  have hd : ∀ c : ℝ, deriv (fun t : ℝ => (t + c) / 2) = fun _ => 1 / 2 := fun c =>
    funext fun t => (((hasDerivAt_id' t).add_const c).div_const 2).deriv
  have hdiff : ∀ c : ℝ, Differentiable ℝ fun t : ℝ => (t + c) / 2 := fun c =>
    (differentiable_id.add_const c).div_const 2
  have hcol : ∀ c : ℝ, (X.column (CouponColour V) (Icc 0 1)).map
      (fun z : S × ℝ => (z.1, (z.2 + c) / 2)) =
        X.column (CouponColour V) (Icc (c / 2) ((1 + c) / 2)) := fun c => by
    rw [show (fun z : S × ℝ => (z.1, (z.2 + c) / 2)) = Prod.map id fun t => (t + c) / 2 from rfl,
      SkeinObject.column_map X (hdiff c) (fun t => by rw [hd]; norm_num),
      image_Icc_eq (hdiff c).continuous
        (fun s t hst => div_le_div_of_nonneg_right (add_le_add_left hst c) zero_le_two)
        zero_le_one, zero_add]
  have h0 := hcol 0
  simp only [add_zero, zero_div] at h0
  rw [h0, hcol 1, SkeinObject.column_union, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

end SkeinDiagram

end Canon
