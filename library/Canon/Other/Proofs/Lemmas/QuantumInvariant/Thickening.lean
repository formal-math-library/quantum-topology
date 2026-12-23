import Canon.Other.Proofs.Skein.SkeinAlgebra.Map
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy

/-!
# Diffeomorphisms isotopic to the identity act trivially on a skein algebra
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

namespace SkeinAlgebra

lemma map_id_apply (x : SkeinAlgebra o R A) :
    inducedMap R A contMDiff_id Function.injective_id (isOrientationPreserving_id o) x = x := by
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmk r L =>
    rw [map_smul, inducedMap_mk]
    refine congrArg (r • ·) (mk_eq_of_isIsotopic o R A (.rel _ _
      (.of_band_eq (Equiv.refl _) (fun _ => false) fun i t => ?_)))
    show L.band i t = tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id id) (L.band i t)
    rw [Prod.map_id, tangentMap_id]
    rfl

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {o' : ManifoldOrientation J F'}

/-- A composite of embeddings of surfaces induces the composite of the maps of skein algebras. -/
lemma map_map {e : F → F'} (he : ContMDiff I J ∞ e) (hei : Function.Injective e)
    (heo : IsOrientationPreserving o o' e)
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace H₀ F₀] [IsManifold I₀ ∞ F₀]
    {o₀ : ManifoldOrientation I₀ F₀} {g : F₀ → F} (hg : ContMDiff I₀ I ∞ g)
    (hgi : Function.Injective g) (hgo : IsOrientationPreserving o₀ o g)
    (x : SkeinAlgebra o₀ R A) :
    inducedMap R A (he.comp hg) (hei.comp hgi)
        (heo.comp hgo (he.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))) x =
      inducedMap R A he hei heo (inducedMap R A hg hgi hgo x) := by
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmk r L =>
    rw [map_smul, map_smul, map_smul, inducedMap_mk, inducedMap_mk, inducedMap_mk]
    refine congrArg (r • ·) (mk_eq_of_isIsotopic o' R A (.rel _ _
      (.of_band_eq (Equiv.refl _) (fun _ => false) fun i t => ?_)))
    show tangentMap _ _ (Prod.map e id) (tangentMap _ _ (Prod.map g id) (L.band i t)) =
      tangentMap _ _ (Prod.map e id ∘ Prod.map g id) (L.band i t)
    rw [tangentMap_comp ((Skein.contMDiff_thicken he).mdifferentiable (by simp))
      ((Skein.contMDiff_thicken hg).mdifferentiable (by simp))]
    rfl

end

/-- Composites of self-embeddings induce composites. -/
lemma map_comp_apply {f g : F → F} (hf : ContMDiff I I ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o f) (hg : ContMDiff I I ∞ g) (hginj : Function.Injective g)
    (hgo : IsOrientationPreserving o o g) (x : SkeinAlgebra o R A) :
    inducedMap R A (hf.comp hg) (hinj.comp hginj)
        (ho.comp hgo (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))) x =
      inducedMap R A hf hinj ho (inducedMap R A hg hginj hgo x) :=
  map_map hf hinj ho hg hginj hgo x

/-- A diffeomorphism smoothly isotopic to the identity induces the identity of the skein
algebra. -/
lemma map_apply_of_isSmoothlyIsotopicToId {P : Set F} {f : F → F} (hf : ContMDiff I I ∞ f)
    (hinj : Function.Injective f) (ho : IsOrientationPreserving o o f)
    (hiso : IsSmoothlyIsotopicToId I P f) (x : SkeinAlgebra o R A) :
    inducedMap R A hf hinj ho x = x := by
  obtain ⟨G, G', hG, hG', hl, -, -, h0, h1⟩ := hiso
  have hs : ∀ s, ContMDiff I I ∞ fun x => G (s, x) := fun s =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hs' : ∀ s, ContMDiff I I ∞ fun x => G' (s, x) := fun s =>
    hG'.comp (contMDiff_const.prodMk contMDiff_id)
  let g : ℝ → F × openUnitInterval → F × openUnitInterval := fun s p => (G (s, p.1), p.2)
  have hg : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun p : ℝ × (F × openUnitInterval) => g p.1 p.2 :=
    (hG.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hinv : ∀ s, Function.LeftInverse (fun p : F × openUnitInterval => (G' (s, p.1), p.2))
      (g s) := fun s p => Prod.ext (hl s p.1) rfl
  have himm : ∀ s x, Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (g s) x) :=
    fun s x => by
      have h₁ : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (g s) x :=
        (((hs s).comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiableAt (by simp)
      have h₂ : MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
          (fun p : F × openUnitInterval => (G' (s, p.1), p.2)) (g s x) :=
        (((hs' s).comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiableAt (by simp)
      have e := mfderiv_comp x h₂ h₁
      rw [(hinv s).comp_eq_id, mfderiv_id] at e
      exact Function.LeftInverse.injective (g := mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        (fun p : F × openUnitInterval => (G' (s, p.1), p.2)) (g s x))
        fun v => (DFunLike.congr_fun e v).symm
  have h0' : g 0 = Prod.map id id := funext fun p => Prod.ext (h0 p.1) rfl
  have h1' : g 1 = Prod.map f id := funext fun p => Prod.ext (h1 p.1) rfl
  have key := SkeinModule.map_eq_of_family (o := Skein.thickeningOrientation o)
    (o' := Skein.thickeningOrientation o) (R := R) (A := A) hg (fun s => (hinv s).injective) himm
    h0' h1' (Skein.contMDiff_thicken contMDiff_id) (Skein.contMDiff_thicken hf)
    (Function.injective_id.prodMap Function.injective_id)
    (hinj.prodMap Function.injective_id)
    (Skein.isOrientationPreserving_thicken contMDiff_id (isOrientationPreserving_id o))
    (Skein.isOrientationPreserving_thicken hf ho)
  exact (LinearMap.congr_fun key x).symm.trans (map_id_apply x)

end SkeinAlgebra

end Canon
