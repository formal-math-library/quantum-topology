import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Isotopy
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.LocalMoves
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.OpenEmbedding
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.SignFunction
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreTube
import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphSign
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The multiplicative sign takes the values `±1`

On links of degree one a multiplicative sign is the spin sign. So the square of the sign of a
knot is the spin sign of two parallel copies, which may be computed in a solid torus about the
knot and therefore in space, where all degrees are trivial.
-/

noncomputable section

open Set Module Filter Function
open scoped Manifold ContDiff Real

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [PathConnectedSpace M] (x₀ : M)

include x₀ in
/-- There is a multiplicative sign function that on links of degree one is the only spin sign. -/
theorem exists_spinSignFunction (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M) :
    ∃ ε : FramedLink I M → ℂ, IsSignFunction o ε ∧
      (∀ L P U, FramedLink.IsDisjointUnion L P U → ε U = ε L * ε P) ∧
      ∀ L, modTwoDegree x₀ L = 1 → ∃ s : ℤˣ, spinSigns L = {s} ∧ ε L = ((s : ℤ) : ℂ) := by
  obtain ⟨ε, hε, -, hmul, hone⟩ := exists_multiplicativeSign (o := o) x₀ hE spinSigns
    (fun L L' h => spinSigns_eq_of_isIsotopic hE h) (fun L LA LB h => spinSigns_kauffmanTriple hE h)
    (fun L L' h => spinSigns_trivialCircle hE h) spinSigns_empty
  refine ⟨ε, hε, hmul, fun L hL => ?_⟩
  let c : FramedLink I M → Prop := fun L => ∃ s : ℤˣ, spinSigns L = {s} ∧ ε L = ((s : ℤ) : ℂ)
  have hflip : ∀ X Y, spinSigns Y = Neg.neg '' spinSigns X → ε Y = -ε X → c X → c Y := by
    rintro X Y hY hεY ⟨s, hs, hεs⟩
    exact ⟨-s, by rw [hY, hs, image_singleton], by simp [hεY, hεs]⟩
  have hback : ∀ X Y, spinSigns Y = Neg.neg '' spinSigns X → ε Y = -ε X → c Y → c X := by
    refine fun X Y hY hεY hc => hflip Y X ?_ (by rw [hεY, neg_neg]) hc
    rw [hY, image_image]
    simp
  have := eq_of_modTwoDegree_eq (x₀ := x₀) o hE c
    (fun X Y h => by simp only [c, spinSigns_eq_of_isIsotopic hE h, hε.isotopic X Y h])
    (fun X XA XB h => by
      obtain ⟨hA, hB⟩ := spinSigns_kauffmanTriple hE h
      obtain ⟨eA, eB⟩ := hε.triple X XA XB h
      exact ⟨propext ⟨hback X XA hA eA, hflip X XA hA eA⟩,
        propext ⟨hback X XB hB eB, hflip X XB hB eB⟩⟩)
    (fun X Y h => by simp only [c, spinSigns_trivialCircle hE h, hε.circle X Y h])
    (L := L) (L' := FramedLink.emptyLink I M) (by simpa using hL)
  exact Eq.mpr this ⟨1, spinSigns_empty, by simp [hone]⟩

omit [PathConnectedSpace M] [FiniteDimensional ℝ E] [T2Space M] in
/-- An embedding with bijective differentials carries a disjoint union to one. -/
lemma isDisjointUnion_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) {L P U : FramedLink I M}
    (h : FramedLink.IsDisjointUnion L P U) :
    FramedLink.IsDisjointUnion (L.map hf hinj himm) (P.map hf hinj himm)
      (U.map hf hinj himm) := by
  refine ⟨?_, ?_⟩
  · rw [FramedLink.image_map, FramedLink.image_map, disjoint_image_iff hinj]
    exact h.1
  · rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, h.2, image_union]

variable {x₀}

/-- Embeddings with bijective differentials keep the squares of the multiplicative signs. -/
theorem sq_sign_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    [PathConnectedSpace N] {y₀ : N} (hE : finrank ℝ E = 3) {εM : FramedLink I M → ℂ}
    {εN : FramedLink J N → ℂ}
    (hM : ∀ L P U, FramedLink.IsDisjointUnion L P U → εM U = εM L * εM P)
    (hM' : ∀ L, modTwoDegree x₀ L = 1 → ∃ s : ℤˣ, spinSigns L = {s} ∧ εM L = ((s : ℤ) : ℂ))
    (hMi : ∀ L L', L.IsIsotopic L' → εM L = εM L')
    (hN : ∀ L P U, FramedLink.IsDisjointUnion L P U → εN U = εN L * εN P)
    (hN' : ∀ L, modTwoDegree y₀ L = 1 → ∃ s : ℤˣ, spinSigns L = {s} ∧ εN L = ((s : ℤ) : ℂ))
    (hNi : ∀ L L', L.IsIsotopic L' → εN L = εN L')
    {f : M → N} (hf : ContMDiff I J ∞ f) (he : Topology.IsEmbedding f)
    (hbij : ∀ x, Bijective (mfderiv I J f x)) (L : FramedLink I M) :
    εN (L.map hf he.injective fun x => (hbij x).1) ^ 2 = εM L ^ 2 := by
  obtain ⟨L', U, hL', hU⟩ := exists_isDisjointUnion hE L L
  have hUf := isDisjointUnion_map hf he.injective (fun x => (hbij x).1) hU
  have hL'f := hL'.map hf he.injective fun x => (hbij x).1
  obtain ⟨s, hs, hεs⟩ := hM' U (by
    rw [(modTwoDegree_of_isDisjointUnion hU).1, ← (modTwoDegree_of_isIsotopic hL').1,
      squareQuotient_mul_self])
  obtain ⟨t, ht, hεt⟩ := hN' (U.map hf he.injective fun x => (hbij x).1) (by
    rw [(modTwoDegree_of_isDisjointUnion hUf).1, ← (modTwoDegree_of_isIsotopic hL'f).1,
      squareQuotient_mul_self])
  have hts : t = s := by
    have h := spinSigns_map_subset hf he hbij U
    rwa [ht, hs, singleton_subset_singleton] at h
  rw [sq, sq]
  conv_lhs => arg 2; rw [hNi _ _ hL'f]
  conv_rhs => arg 2; rw [hMi _ _ hL']
  rw [← hN _ _ _ hUf, ← hM _ _ _ hU, hεt, hεs, hts]

omit [T2Space M] in
/-- An injective orientation preserving smooth map between three-manifolds without boundary is an
embedding with bijective differentials. -/
lemma isEmbedding_and_bijective {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [I.Boundaryless]
    [BoundarylessManifold J N] (hE : finrank ℝ E = 3) (hE' : finrank ℝ E' = 3)
    {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (ho : IsOrientationPreserving o o' f) :
    Topology.IsEmbedding f ∧ ∀ x, Bijective (mfderiv I J f x) := by
  have hbij : ∀ x, Bijective (differential I J f x) := fun x => by
    have h : Injective (differential I J f x) := ho.injective_mfderiv x
    exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hE.trans hE'.symm)).1 h⟩
  refine ⟨(Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuous hinj
    (IsOpenMap.of_nhds_le fun x => ?_)).isEmbedding, hbij⟩
  exact (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hf.contMDiffOn hinj.injOn (mem_univ x)
    (hbij x)).1.ge

variable (o : ManifoldOrientation I M)

/-- An oriented connected three-manifold without boundary has a sign of framed links with values
`±1` that isotopy and trivial circles keep, that flips at Kauffman triples and that is
multiplicative on disjoint unions. -/
theorem exists_isFlipSign [BoundarylessManifold I M] (hE : finrank ℝ E = 3) :
    ∃ ε : FramedLink I M → ℤˣ, IsFlipSign o ε ∧
      ∀ L L', IsTrivialCircleExtension o L L' → ε L' = ε L := by
  classical
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨ε, hε, hmul, hdeg⟩ := exists_spinSignFunction x₀ hE o
  -- the model solid torus and space
  have hV : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = 3 := by simp
  have hR : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let oV := SolidTorus.orientation
  obtain ⟨εV, hεV, hmulV, hdegV⟩ :=
    exists_spinSignFunction ((1, 0) : Circle × ℂ) hV oV
  obtain ⟨εR, hεR, hmulR, hdegR⟩ :=
    exists_spinSignFunction (0 : EuclideanSpace ℝ (Fin 3)) hR (standardOrientation 3)
  set C := SolidTorus.framedParallelCores 0 1
  -- the value on the core is that of a knot in space
  have hcore : εV C ^ 2 = 1 := by
    obtain ⟨O, -, hO, -⟩ :=
      exists_trivialCircle (0 : EuclideanSpace ℝ (Fin 3)) (standardOrientation 3) hR
    obtain ⟨τ, -, -, -, hτ, hinj, ho, -⟩ :=
      SolidTorus.exists_coreTube hR (standardOrientation 3) O ⟨0, by omega⟩
    obtain ⟨he, hbij⟩ := isEmbedding_and_bijective hV hR hτ hinj ho
    rw [← sq_sign_map hV hmulV hdegV hεV.isotopic hmulR hdegR hεR.isotopic hτ he hbij]
    obtain ⟨g, hg⟩ := exists_loopRepresents_curve (C.map hτ he.injective fun x => (hbij x).1)
      (0 : EuclideanSpace ℝ (Fin 3))
    obtain ⟨s, -, hs⟩ := hdegR (C.map hτ he.injective fun x => (hbij x).1) (by
      rw [modTwoDegree_eq_prod _ g hg]
      exact Finset.prod_eq_one fun i _ => by rw [Subsingleton.elim (g i) 1, map_one])
    rw [hs]
    norm_cast
    exact congrArg Units.val (Int.units_sq s)
  -- every class is that of the core of a tube
  have hknot : ∀ a, ∃ K : FramedLink I M, modTwoDegree x₀ K = a ∧ ε K ^ 2 = 1 := by
    intro a
    obtain ⟨g, rfl⟩ := squareClass_surjective a
    obtain ⟨K, hK, -, hg⟩ := exists_knot_disjoint hE (FramedLink.emptyLink I M) g
    obtain ⟨τ, r, u, -, hτ, hinj, ho, -, -, -, hband⟩ :=
      SolidTorus.exists_coreTube hE o K ⟨0, by omega⟩
    obtain ⟨he, hbij⟩ := isEmbedding_and_bijective hV hE hτ hinj ho
    refine ⟨C.map hτ he.injective fun x => (hbij x).1, ?_, ?_⟩
    · rw [modTwoDegree_eq_prod _ (fun _ => g) fun i => ?_]
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_one _
      · have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
        subst hi
        refine Eq.mpr (congrArg (fun γ => LoopRepresents γ g) (funext fun t => ?_))
            (hg ⟨0, by omega⟩)
        have h := congrArg Bundle.TotalSpace.proj (hband t 0 0)
        refine Eq.trans ?_ h
        show τ (SolidTorus.coreRibbon 0 0 (t, 0)) = τ _
        refine congrArg τ ?_
        simp [SolidTorus.coreRibbon, SolidTorus.coverPoint, SolidTorus.cover, tangentMap]
    · rw [sq_sign_map hV hmulV hdegV hεV.isotopic hmul hdeg hε.isotopic hτ he hbij, hcore]
  have hsq : ∀ L, ε L ^ 2 = 1 := fun L => by
    obtain ⟨K, hKd, hK⟩ := hknot (modTwoDegree x₀ L)
    rw [← hK]
    exact eq_of_modTwoDegree_eq o hE (fun X => ε X ^ 2)
      (fun X Y h => by rw [hε.isotopic X Y h])
      (fun X XA XB h => by rw [(hε.triple X XA XB h).1, (hε.triple X XA XB h).2]; simp)
      (fun X Y h => by rw [hε.circle X Y h]) hKd.symm
  let η : FramedLink I M → ℤˣ := fun L => if ε L = 1 then 1 else -1
  have hη : ∀ L, ((η L : ℤ) : ℂ) = ε L := fun L => by
    simp only [η]
    split_ifs with h
    · simp [h]
    · simp [((sq_eq_one_iff.1 (hsq L)).resolve_left h)]
  have hinjη : ∀ {a b : ℤˣ}, ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ) → a = b := fun h =>
    Units.ext (Int.cast_injective h)
  exact ⟨η, ⟨fun h => hinjη (by rw [hη, hη, hε.isotopic _ _ h]),
    fun h => ⟨hinjη (by simp [hη, (hε.triple _ _ _ h).1]),
      hinjη (by simp [hη, (hε.triple _ _ _ h).2])⟩,
    fun L L' h => hinjη (by simp [hη, hmul _ _ _ (FramedLink.isDisjointUnion_union L L' h)])⟩,
    fun L L' h => hinjη (by rw [hη, hη, hε.circle L L' h])⟩

end Canon.Skein
