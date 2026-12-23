import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.UnionAssoc
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Splitting off one handlebody

The standard handlebodies of the genera `g :: l` are the one of genus `g` together with those of
`l` lifted by two. Every framed link in them splits accordingly, and a skein of one part which
pairs to zero with all links outside that part still does so beside any skein of the other part.
So the state space is finitely generated as soon as that of each single handlebody is.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Framed points over an open subset which form a framed link come from a framed link of the
subset. -/
lemma IsFramedLinkBand.exists_lift {n : ℕ} {b : Fin n → ℝ → TangentBundle I M}
    (hb : IsFramedLinkBand b) (U : TopologicalSpace.Opens M) (hU : ∀ i t, (b i t).proj ∈ U) :
    ∃ band : Fin n → ℝ → TangentBundle I U, IsFramedLinkBand band ∧
      ∀ i t, tangentMap I I (Subtype.val : U → M) (band i t) = b i t := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · exact ⟨isEmptyElim, ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim⟩
  have : Nonempty U := ⟨⟨_, hU i₀ 0⟩⟩
  let r : M → U := fun x => if h : x ∈ U then ⟨x, h⟩ else Classical.arbitrary U
  have hr : ∀ x ∈ U, ContMDiffAt I I ∞ r x := fun x hx => by
    refine (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).1 ?_
    have : (fun y : U => r y) = id := funext fun y => dif_pos y.2
    rw [this]
    exact contMDiff_id.contMDiffAt
  have hf : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hrf : r ∘ (Subtype.val : U → M) = id := funext fun y => dif_pos y.2
  have himm : ∀ y, Function.Injective (mfderiv I I (Subtype.val : U → M) y) := fun y => by
    have h := mfderiv_comp y ((hr _ y.2).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    rw [hrf, mfderiv_id] at h
    exact Function.LeftInverse.injective (g := mfderiv I I r (y : M))
      fun v => (DFunLike.congr_fun h v).symm
  have key : ∀ i t,
      tangentMap I I (Subtype.val : U → M) (tangentMap I I r (b i t)) = b i t := by
    intro i t
    rw [← tangentMap_comp_at _ (hf.mdifferentiableAt (by simp))
      ((hr _ (hU i t)).mdifferentiableAt (by simp))]
    rcases hp : b i t with ⟨z, v⟩
    have hz : z ∈ U := by
      have := hU i t
      rwa [hp] at this
    have he : (Subtype.val : U → M) ∘ r =ᶠ[𝓝 z] id := by
      filter_upwards [U.isOpen.mem_nhds hz] with y hy
      simp [r, dif_pos (show y ∈ U from hy)]
    show (⟨((Subtype.val : U → M) ∘ r) z, mfderiv I I ((Subtype.val : U → M) ∘ r) z v⟩ :
      TangentBundle I M) = ⟨z, v⟩
    rw [he.mfderiv_eq, mfderiv_id, he.eq_of_nhds]
    rfl
  refine ⟨fun i t => tangentMap I I r (b i t), ?_, key⟩
  refine .of_map (fun i t => ?_) hf Subtype.val_injective himm (by simpa only [key] using hb)
  have hV : IsOpen (Bundle.TotalSpace.proj ⁻¹' (U : Set M) : Set (TangentBundle I M)) :=
    U.isOpen.preimage (FiberBundle.continuous_proj _ _)
  have hrT : ContMDiffOn I.tangent I.tangent ∞ (tangentMap I I r)
      (Bundle.TotalSpace.proj ⁻¹' (U : Set M)) := by
    refine (ContMDiffOn.contMDiffOn_tangentMapWithin (n := ∞)
      (fun z hz => (hr z hz).contMDiffWithinAt) (by simp) U.isOpen.uniqueMDiffOn).congr
      fun p hp => ?_
    exact (tangentMapWithin_eq_tangentMap (U.isOpen.uniqueMDiffWithinAt hp)
      ((hr _ hp).mdifferentiableAt (by simp))).symm
  exact ((hrT (b i t) (hU i t)).contMDiffAt (hV.mem_nhds (hU i t))).comp t (hb.smooth i t)

/-- A framed link restricted to some of its components. -/
lemma IsFramedLinkBand.comp_injective {n m : ℕ} {b : Fin n → ℝ → TangentBundle I M}
    (hb : IsFramedLinkBand b) {e : Fin m → Fin n} (he : Function.Injective e) :
    IsFramedLinkBand fun i => b (e i) :=
  ⟨fun _ => hb.smooth _, fun _ => hb.periodic _,
    fun _ _ s t h => ⟨he (hb.injective _ _ s t h).1, (hb.injective _ _ s t h).2⟩,
    fun _ t => hb.independent _ t⟩

end Lift

namespace BHMVPlanar

/-- Space raised by two. -/
def raiseTwo (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + (2 : ℝ) • EuclideanSpace.single 2 1

/-- Space lowered by two. -/
def lowerTwo (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p - (2 : ℝ) • EuclideanSpace.single 2 1

lemma contMDiff_raiseTwo : ContMDiff (𝓡 3) (𝓡 3) ∞ raiseTwo :=
  (contDiff_id.add contDiff_const).contMDiff

lemma contMDiff_lowerTwo : ContMDiff (𝓡 3) (𝓡 3) ∞ lowerTwo :=
  (contDiff_id.sub contDiff_const).contMDiff

lemma isOrientationPreserving_of_hasFDerivAt_id
    {f : (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ p, HasFDerivAt f (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) f := fun p => by
  rw [Skein.Closure.differential_eq_fderiv, (hf p).fderiv]
  exact preservesOrientation_id _

lemma isOrientationPreserving_raiseTwo :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) raiseTwo :=
  isOrientationPreserving_of_hasFDerivAt_id fun p => (hasFDerivAt_id p).add_const _

lemma isOrientationPreserving_lowerTwo :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) lowerTwo :=
  isOrientationPreserving_of_hasFDerivAt_id fun p => (hasFDerivAt_id p).sub_const _

variable (g : ℕ) (l : List ℕ)

lemma mem_union_cons {p : (EuclideanSpace ℝ (Fin 3))} :
    p ∈ standardHandlebodyUnion (g :: l) ↔
      p ∈ standardHandlebodyUnion [g] ∨ lowerTwo p ∈ standardHandlebodyUnion l := by
  have hl : ∀ k : ℕ, lowerTwo p - (2 * k : ℝ) • EuclideanSpace.single 2 1 =
      p - (2 * ((k + 1 : ℕ) : ℝ)) • EuclideanSpace.single 2 1 := fun k => by
    rw [lowerTwo, sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  simp only [standardHandlebodyUnion, TopologicalSpace.Opens.mem_mk, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    cases k with
    | zero => exact .inl ⟨⟨0, by simp⟩, by simpa using h⟩
    | succ k =>
      refine .inr ⟨⟨k, by simpa using hk⟩, ?_⟩
      rw [hl]
      simpa using h
  · rintro (⟨⟨k, hk⟩, h⟩ | ⟨⟨k, hk⟩, h⟩)
    · obtain rfl : k = 0 := by simpa using hk
      exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · rw [hl] at h
      exact ⟨⟨k + 1, by simpa using hk⟩, by simpa using h⟩

/-- The first handlebody among those of `g :: l`. -/
def firstIncl (x : standardHandlebodyUnion [g]) : standardHandlebodyUnion (g :: l) :=
  ⟨x, (mem_union_cons g l).2 (.inl x.2)⟩

/-- The remaining handlebodies, lifted by two. -/
def restIncl (x : standardHandlebodyUnion l) : standardHandlebodyUnion (g :: l) :=
  ⟨raiseTwo x, (mem_union_cons g l).2 (.inr (by simp [lowerTwo, raiseTwo]))⟩

lemma firstIncl_injective : Function.Injective (firstIncl g l) := fun _ _ h =>
  Subtype.ext (congrArg Subtype.val h :)

lemma restIncl_injective : Function.Injective (restIncl g l) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h :))

lemma contMDiff_firstIncl : ContMDiff (𝓡 3) (𝓡 3) ∞ (firstIncl g l) := fun p =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ (firstIncl g l) univ p).1 (contMDiff_subtype_val p)

lemma contMDiff_restIncl : ContMDiff (𝓡 3) (𝓡 3) ∞ (restIncl g l) := fun p =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ (restIncl g l) univ p).1
    ((contMDiff_raiseTwo.comp contMDiff_subtype_val) p)

lemma isOrientationPreserving_firstIncl :
    IsOrientationPreserving (standardHandlebodyOrientation [g])
      (standardHandlebodyOrientation (g :: l)) (firstIncl g l) := fun p =>
  PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation _ _)
    (isOrientationPreserving_standardHandlebodyOrientation [g] p)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_firstIncl g l).mdifferentiableAt (by simp))

lemma isOrientationPreserving_restIncl :
    IsOrientationPreserving (standardHandlebodyOrientation l)
      (standardHandlebodyOrientation (g :: l)) (restIncl g l) := fun p =>
  PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation _ _)
    ((isOrientationPreserving_raiseTwo.comp
      (isOrientationPreserving_standardHandlebodyOrientation l)
      (contMDiff_raiseTwo.mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) p)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_restIncl g l).mdifferentiableAt (by simp))

lemma disjoint_range_firstIncl_restIncl :
    Disjoint (range (firstIncl g l)) (range (restIncl g l)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨k, -, -, hk⟩ := mem_standardHandlebodyUnion.1 x.2
  obtain ⟨j, -, -, hj⟩ := mem_standardHandlebodyUnion.1 y.2
  have h2 : (y : EuclideanSpace ℝ (Fin 3)) 2 + 2 = (x : EuclideanSpace ℝ (Fin 3)) 2 := by
    simpa [restIncl, firstIncl, raiseTwo] using
      congrArg (fun v : standardHandlebodyUnion (g :: l) => (v : EuclideanSpace ℝ (Fin 3)) 2) hy
  obtain ⟨k, hk0⟩ := k
  obtain rfl : k = 0 := by simpa using hk0
  simp only [Nat.cast_zero, mul_zero, sub_zero, mem_Ioo] at hk
  have : (0 : ℝ) ≤ 2 * ((j : ℕ) : ℝ) := by positivity
  linarith [hj.1, hk.2]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A class in the radical stays there when it is moved by a translation of space: it pairs to
zero with every link outside the translated handlebodies. -/
lemma unionMap_eq_zero_of_shift {genera : List ℕ}
    {τ σ : (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    (hτ : ContMDiff (𝓡 3) (𝓡 3) ∞ τ) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (hτo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) τ)
    (hσo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) σ)
    (hστ : Function.LeftInverse σ τ) (hτσ : Function.RightInverse σ τ)
    {f : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)} (hfe : f = τ ∘
      Subtype.val)
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfinj : Function.Injective f)
    (hfo : IsOrientationPreserving (standardHandlebodyOrientation genera)
      (standardOrientation 3) f)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK : Disjoint K.image (range f))
    {x : SkeinModule (standardHandlebodyOrientation genera) R A} (hx : x ∈ (pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera))) :
    SkeinModule.unionMap R A hf hfinj hfo K hK x = 0 := by
  subst hfe
  have hK' : Disjoint (K.map hσ hτσ.injective hσo.injective_mfderiv).image
      (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))) := by
    rw [FramedLink.image_map, Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨u, hu⟩
    exact Set.disjoint_left.1 hK hq ⟨u, by simp [hu, hτσ q]⟩
  have key : ∀ M, SkeinModule.unionMap R A hf hfinj hfo K hK (SkeinModule.mk _ R A M) =
      SkeinModule.map R A hτ hστ.injective hτo
        (SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
          (U := standardHandlebodyUnion genera)) Subtype.val_injective
          (isOrientationPreserving_standardHandlebodyOrientation genera) _ hK'
          (SkeinModule.mk _ R A M)) := fun M => by
    rw [SkeinModule.unionMap_mk, SkeinModule.unionMap_mk, SkeinModule.map_mk,
      FramedLink.map_union_eq _ _ _ hτ hστ.injective hτo.injective_mfderiv (by
        rw [FramedLink.image_map, FramedLink.image_map (L := K.map _ _ _),
          Set.disjoint_image_iff hστ.injective]
        exact FramedLink.disjoint_image_map _ _ _ _ hK')]
    refine congrArg (SkeinModule.mk _ R A) (FramedLink.union_congr M.map_map.symm ?_ _ _)
    rw [FramedLink.map_map (hgf := hτ.comp hσ) (hgfinj := hστ.injective.comp hτσ.injective)
      (hgfimm := injective_mfderiv_comp hτ hσ hτo.injective_mfderiv hσo.injective_mfderiv),
      FramedLink.map_congr K hτσ.comp_eq_id (hf' := contMDiff_id)
        (hinj' := Function.injective_id)
        (himm' := fun y => by rw [mfderiv_id]; exact Function.injective_id)]
    exact K.map_id_eq.symm
  have h := LinearMap.congr_fun (SkeinModule.hom_ext
    (g := SkeinModule.unionMap R A hf hfinj hfo K hK)
    (h := (SkeinModule.map R A hτ hστ.injective hτo).comp (SkeinModule.unionMap R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera)
      _ hK')) key) x
  rw [h, LinearMap.comp_apply, mem_pairingRadical.1 hx _ hK', map_zero]

/-- A skein of one part which pairs to zero with every link outside it does so also beside any
skein of a part with disjoint range. -/
lemma union₂_mem_rad {gs hs ls : List ℕ}
    {u : standardHandlebodyUnion gs → standardHandlebodyUnion ls}
    {v : standardHandlebodyUnion hs → standardHandlebodyUnion ls}
    (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u) (huinj : Function.Injective u)
    (huo : IsOrientationPreserving (standardHandlebodyOrientation gs)
      (standardHandlebodyOrientation ls) u)
    (hv : ContMDiff (𝓡 3) (𝓡 3) ∞ v) (hvinj : Function.Injective v)
    (hvo : IsOrientationPreserving (standardHandlebodyOrientation hs)
      (standardHandlebodyOrientation ls) v)
    (huv : Disjoint (range u) (range v))
        {τ σ : (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    (hτ : ContMDiff (𝓡 3) (𝓡 3) ∞ τ) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (hτo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) τ)
    (hσo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) σ)
    (hστ : Function.LeftInverse σ τ) (hτσ : Function.RightInverse σ τ)
    (hue : Subtype.val ∘ u = τ ∘ Subtype.val)
    {x : SkeinModule (standardHandlebodyOrientation gs) R A} (hx : x ∈ (pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion gs))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation gs)))
    (y : SkeinModule (standardHandlebodyOrientation hs) R A) :
    SkeinModule.union₂ R A hu huinj huo hv hvinj hvo huv x y ∈ (pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion ls))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation ls)) := by
  induction y using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hmk r L₂ =>
    rw [map_smul]
    refine Submodule.smul_mem _ r (mem_pairingRadical.2 fun K hK => ?_)
    have key : ∀ L₁, SkeinModule.unionMap R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion ls))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation ls) K hK
          (SkeinModule.union₂ R A hu huinj huo hv hvinj hvo huv (SkeinModule.mk _ R A L₁)
            (SkeinModule.mk _ R A L₂)) =
        SkeinModule.unionMap R A
          ((contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion ls)).comp hu)
          (Subtype.val_injective.comp huinj)
          ((isOrientationPreserving_standardHandlebodyOrientation ls).comp huo
            ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
            (hu.mdifferentiable (by simp)))
          (((L₂.map hv hvinj hvo.injective_mfderiv).map
            (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion ls))
            Subtype.val_injective
            (isOrientationPreserving_standardHandlebodyOrientation ls).injective_mfderiv).union K
            (FramedLink.disjoint_image_map _ _ _ _ hK))
          (FramedLink.disjoint_map_union_range hv hvinj hvo.injective_mfderiv
            contMDiff_subtype_val Subtype.val_injective
            (isOrientationPreserving_standardHandlebodyOrientation ls).injective_mfderiv hK huv
            L₂)
          (SkeinModule.mk _ R A L₁) := fun L₁ => by
      rw [SkeinModule.union₂_mk]
      exact SkeinModule.unionMap_mk_union _ _ _ hu huinj huo hv hvinj hvo.injective_mfderiv huv
        K hK L₁ L₂ _
    have h := LinearMap.congr_fun (SkeinModule.hom_ext
      (g := (SkeinModule.unionMap R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion ls))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation ls) K
          hK).comp
        ((SkeinModule.union₂ R A hu huinj huo hv hvinj hvo huv).flip (SkeinModule.mk _ R A L₂)))
      (h := SkeinModule.unionMap R A _ _ _ _ _) key) x
    exact h.trans (unionMap_eq_zero_of_shift R A hτ hσ hτo hσo hστ hτσ hue _ _ _ _ _ hx)

/-- The union of two skeins does not depend on their order. -/
lemma union₂_swap {gs hs ls : List ℕ}
    {u : standardHandlebodyUnion gs → standardHandlebodyUnion ls}
    {v : standardHandlebodyUnion hs → standardHandlebodyUnion ls}
    (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u) (huinj : Function.Injective u)
    (huo : IsOrientationPreserving (standardHandlebodyOrientation gs)
      (standardHandlebodyOrientation ls) u)
    (hv : ContMDiff (𝓡 3) (𝓡 3) ∞ v) (hvinj : Function.Injective v)
    (hvo : IsOrientationPreserving (standardHandlebodyOrientation hs)
      (standardHandlebodyOrientation ls) v)
    (huv : Disjoint (range u) (range v)) (x y) :
    SkeinModule.union₂ R A hu huinj huo hv hvinj hvo huv x y =
      SkeinModule.union₂ R A hv hvinj hvo hu huinj huo huv.symm y x := by
  have key : SkeinModule.union₂ R A hu huinj huo hv hvinj hvo huv =
      (SkeinModule.union₂ R A hv hvinj hvo hu huinj huo huv.symm).flip :=
    SkeinModule.hom_ext fun L => SkeinModule.hom_ext fun K => by
      rw [LinearMap.flip_apply, SkeinModule.union₂_mk, SkeinModule.union₂_mk,
        SkeinModule.mk_eq_mk_of_isIsotopic
          (.rel _ _ (FramedLink.union_comm_isotopyStep _ _ _))]
  rw [key]
  rfl

/-- The class of the union of a skein of the first handlebody and one of the others. -/
def splitMap : SkeinModule (standardHandlebodyOrientation [g]) R A →ₗ[R]
    SkeinModule (standardHandlebodyOrientation l) R A →ₗ[R] bhmvStateSpace R A (g :: l) :=
  LinearMap.compr₂ (SkeinModule.union₂ R A (contMDiff_firstIncl g l) (firstIncl_injective g l)
    (isOrientationPreserving_firstIncl g l) (contMDiff_restIncl g l) (restIncl_injective g l)
    (isOrientationPreserving_restIncl g l) (disjoint_range_firstIncl_restIncl g l))
    (Submodule.mkQ _)

lemma splitMap_eq_zero_left {x} (hx : x ∈ (pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]))) (y) :
          splitMap g l R A x y = 0 := by
  have h := union₂_mem_rad R A (contMDiff_firstIncl g l) (firstIncl_injective g l)
    (isOrientationPreserving_firstIncl g l) (contMDiff_restIncl g l) (restIncl_injective g l)
    (isOrientationPreserving_restIncl g l) (disjoint_range_firstIncl_restIncl g l)
    (contMDiff_id (I := 𝓡 3) (M := (EuclideanSpace ℝ (Fin 3)))) contMDiff_id
        (isOrientationPreserving_id _)
    (isOrientationPreserving_id _) (fun _ => rfl) (fun _ => rfl) rfl hx y
  rw [splitMap, LinearMap.compr₂_apply, Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).2 h

lemma splitMap_eq_zero_right (x) {y} (hy : y ∈ (pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion l))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation l))) : splitMap
          g l R A x y = 0 := by
  have h := union₂_mem_rad R A (contMDiff_restIncl g l) (restIncl_injective g l)
    (isOrientationPreserving_restIncl g l) (contMDiff_firstIncl g l) (firstIncl_injective g l)
    (isOrientationPreserving_firstIncl g l) (disjoint_range_firstIncl_restIncl g l).symm
    contMDiff_raiseTwo contMDiff_lowerTwo isOrientationPreserving_raiseTwo
    isOrientationPreserving_lowerTwo (fun p => by simp [raiseTwo, lowerTwo])
    (fun p => by simp [raiseTwo, lowerTwo]) rfl hy x
  rw [splitMap, LinearMap.compr₂_apply, Submodule.mkQ_apply, union₂_swap]
  exact (Submodule.Quotient.mk_eq_zero _).2 h

/-- The class of the union, as a bilinear map of the state spaces of the two parts. -/
def splitQuot : bhmvStateSpace R A [g] →ₗ[R] bhmvStateSpace R A l →ₗ[R]
    bhmvStateSpace R A (g :: l) :=
  Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _ (splitMap g l R A).flip
    fun _ hy => LinearMap.mem_ker.2
      (LinearMap.ext fun x => splitMap_eq_zero_right g l R A x hy)))
    fun _ hx => LinearMap.mem_ker.2 (Submodule.linearMap_qext _
      (LinearMap.ext fun y => splitMap_eq_zero_left g l R A hx y))

/-- Every framed link of the handlebodies has the framed points of one in the first together with
one in the others, and its vector is the class of their union. -/
lemma exists_split (L : FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l))) :
    ∃ (L₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
      (L₂ : FramedLink (𝓡 3) (standardHandlebodyUnion l)),
      bhmvStateSpace.vector R A L =
        splitQuot g l R A (bhmvStateSpace.vector R A L₁) (bhmvStateSpace.vector R A L₂) ∧
      L.support = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' L₁.support ∪
        tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' L₂.support := by
  classical
  let P : Fin L.numComponents → Prop := fun i =>
    (L.curve i 0 : EuclideanSpace ℝ (Fin 3)) ∈ standardHandlebodyUnion [g]
  have hv := (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion (g :: l))
    (n := ∞))
  have himm := (isOrientationPreserving_standardHandlebodyOrientation (g :: l)).injective_mfderiv
  have hb := L.isFramedLinkBand.map hv Subtype.val_injective himm
  have hin : ∀ i t, (L.curve i t : EuclideanSpace ℝ (Fin 3)) ∈ standardHandlebodyUnion [g] ↔ P i
      :=
    fun i t => by
    have hc : Continuous fun t => (L.curve i t : EuclideanSpace ℝ (Fin 3)) :=
      continuous_subtype_val.comp (L.isFramedLinkBand.contMDiff_proj i).continuous
    have hopen₁ := ((standardHandlebodyUnion [g]).isOpen.preimage hc)
    have hopen₂ := (((standardHandlebodyUnion l).isOpen.preimage
      contMDiff_lowerTwo.continuous).preimage hc)
    have hcompl :
        ((fun t => (L.curve i t : EuclideanSpace ℝ (Fin 3))) ⁻¹'
            (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3))))ᶜ =
        (fun t => (L.curve i t : EuclideanSpace ℝ (Fin 3))) ⁻¹'
            (lowerTwo ⁻¹' standardHandlebodyUnion l) := by
      ext s
      refine ⟨fun h => (((mem_union_cons g l).1 (L.curve i s).2).resolve_left h :), 
        fun h h' => Set.disjoint_left.1 (disjoint_range_firstIncl_restIncl g l)
          (show L.curve i s ∈ range (firstIncl g l) from ⟨⟨_, h'⟩, rfl⟩)
          ⟨⟨_, h⟩, Subtype.ext (by simp [restIncl, raiseTwo, lowerTwo])⟩⟩
    have hclopen : IsClopen ((fun t => (L.curve i t : EuclideanSpace ℝ (Fin 3))) ⁻¹'
        (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :=
            ⟨⟨hcompl ▸ hopen₂⟩, hopen₁⟩
    rcases isClopen_iff.1 hclopen with h | h
    · exact iff_of_false (fun a => (Set.ext_iff.1 h t).1 a) fun a => (Set.ext_iff.1 h 0).1 a
    · exact iff_of_true ((Set.ext_iff.1 h t).2 trivial) ((Set.ext_iff.1 h 0).2 trivial)
  let e₁ := Fintype.equivFin {i // P i}
  let e₂ := Fintype.equivFin {i // ¬ P i}
  obtain ⟨b₁, hb₁, hb₁'⟩ := (hb.comp_injective
    (Subtype.val_injective.comp e₁.symm.injective)).exists_lift (standardHandlebodyUnion [g])
    fun j t => (hin _ t).2 (e₁.symm j).2
  have hlow := hb.map contMDiff_lowerTwo (fun a b h => sub_left_injective h)
    isOrientationPreserving_lowerTwo.injective_mfderiv
  obtain ⟨b₂, hb₂, hb₂'⟩ := (hlow.comp_injective
    (Subtype.val_injective.comp e₂.symm.injective)).exists_lift (standardHandlebodyUnion l)
    fun j t => ((mem_union_cons g l).1 (L.curve _ t).2).resolve_left
      fun h => (e₂.symm j).2 ((hin _ t).1 h)
  let e := ((Equiv.sumCompl P).symm.trans (e₁.sumCongr e₂)).trans finSumFinEquiv
  suffices hband : ∀ i t, Fin.append
      (fun j t => tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) (b₁ j t))
      (fun j t => tangentMap (𝓡 3) (𝓡 3) (restIncl g l) (b₂ j t)) (e i) t = L.band i t by
    refine ⟨⟨_, b₁, hb₁⟩, ⟨_, b₂, hb₂⟩, ?_, ?_⟩
    · show Submodule.Quotient.mk (SkeinModule.mk _ R A L) = Submodule.Quotient.mk _
      rw [SkeinModule.union₂_mk]
      exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
        (.rel _ _ (FramedLink.IsotopyStep.of_band_eq e (fun _ => false) fun i t => hband i t)))
    · show _ = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' (⋃ i, range (b₁ i)) ∪
        tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' ⋃ i, range (b₂ i)
      refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
        rw [← hband i t]
        induction e i using Fin.addCases with
        | left j => exact .inl ⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, (Fin.append_left ..).symm ▸ rfl⟩
        | right j => exact .inr ⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, (Fin.append_right ..).symm ▸ rfl⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        · obtain ⟨i, hi⟩ := e.surjective (Fin.castAdd _ j)
          exact mem_iUnion.2 ⟨i, t, by rw [← hband i t, hi, Fin.append_left]⟩
        · obtain ⟨i, hi⟩ := e.surjective (Fin.natAdd _ j)
          exact mem_iUnion.2 ⟨i, t, by rw [← hband i t, hi, Fin.append_right]⟩
  intro i t
  obtain ⟨z, rfl⟩ := (Equiv.sumCompl P).surjective i
  apply injective_tangentMap Subtype.val_injective himm
  rcases z with z | z
  · have he : (((Equiv.sumCompl P).symm.trans (e₁.sumCongr e₂)).trans finSumFinEquiv)
        (Equiv.sumCompl P (.inl z)) = Fin.castAdd _ (e₁ z) := by simp
    show tangentMap (𝓡 3) (𝓡 3) _ (Fin.append
      (fun i t => tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) (b₁ i t))
      (fun i t => tangentMap (𝓡 3) (𝓡 3) (restIncl g l) (b₂ i t)) _ t) = _
    erw [he, Fin.append_left]
    rw [← tangentMap_comp_at _ (hv.mdifferentiableAt (by simp))
      ((contMDiff_firstIncl g l).mdifferentiableAt (by simp))]
    exact (hb₁' (e₁ z) t).trans (by simp)
  · have he : (((Equiv.sumCompl P).symm.trans (e₁.sumCongr e₂)).trans finSumFinEquiv)
        (Equiv.sumCompl P (.inr z)) = Fin.natAdd _ (e₂ z) := by simp
    show tangentMap (𝓡 3) (𝓡 3) _ (Fin.append
      (fun i t => tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) (b₁ i t))
      (fun i t => tangentMap (𝓡 3) (𝓡 3) (restIncl g l) (b₂ i t)) _ t) = _
    erw [he, Fin.append_right]
    rw [← tangentMap_comp_at _ (hv.mdifferentiableAt (by simp))
      ((contMDiff_restIncl g l).mdifferentiableAt (by simp)),
      show (Subtype.val : standardHandlebodyUnion (g :: l) → EuclideanSpace ℝ (Fin 3)) ∘
          restIncl g l =
        raiseTwo ∘ Subtype.val from rfl,
      tangentMap_comp_at _ (contMDiff_raiseTwo.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)), hb₂',
      ← tangentMap_comp_at _ (contMDiff_raiseTwo.mdifferentiableAt (by simp))
        (contMDiff_lowerTwo.mdifferentiableAt (by simp)),
      show raiseTwo ∘ lowerTwo = id from funext fun p => by simp [raiseTwo, lowerTwo],
      tangentMap_id]
    simp

/-- The state space of a list of genera is finitely generated once the state space of every single
genus is. -/
theorem finite_bhmvStateSpace_of_forall_singleton
    (h : ∀ g : ℕ, Module.Finite R (bhmvStateSpace R A [g])) :
    ∀ genera : List ℕ, Module.Finite R (bhmvStateSpace R A genera) := by
  intro genera
  induction genera with
  | nil =>
    have hempty : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion []), L.numComponents = 0 :=
      fun L => Nat.eq_zero_of_not_pos fun hp => by
        obtain ⟨k, -⟩ := mem_standardHandlebodyUnion.1 (L.curve ⟨0, hp⟩ 0).2
        exact k.elim0
    refine Module.Finite.of_surjective
      (LinearMap.toSpanSingleton R _ (bhmvStateSpace.vector R A (FramedLink.emptyLink _ _))) ?_
    intro v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    induction x using SkeinModule.induction_on with
    | h0 => exact ⟨0, by simp⟩
    | hadd a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, hc, hd]; rfl⟩
    | hmk r L =>
      refine ⟨r, ?_⟩
      rw [LinearMap.toSpanSingleton_apply, Submodule.Quotient.mk_smul]
      refine congrArg (r • ·) (congrArg Submodule.Quotient.mk ?_)
      exact (SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ (.of_band_eq
        (finCongr (hempty L)) (fun _ => false) fun i => Fin.elim0 (finCongr (hempty L) i)))).symm
  | cons g l ih =>
    have := h g
    let B := splitQuot g l R A
    refine ⟨?_⟩
    have hfg := Submodule.FG.map₂ B Module.Finite.fg_top (ih.fg_top)
    convert hfg
    refine (Submodule.eq_top_iff'.2 fun v => ?_).symm
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    induction x using SkeinModule.induction_on with
    | h0 => simp
    | hadd a b ha hb => exact Submodule.add_mem _ ha hb
    | hmk r L =>
      rw [Submodule.Quotient.mk_smul]
      refine Submodule.smul_mem _ r ?_
      obtain ⟨L₁, L₂, hL, -⟩ := exists_split g l R A L
      rw [show Submodule.Quotient.mk (SkeinModule.mk _ R A L) = _ from hL]
      exact Submodule.apply_mem_map₂ B (m := Submodule.Quotient.mk (SkeinModule.mk _ R A L₁))
        (n := Submodule.Quotient.mk (SkeinModule.mk _ R A L₂)) trivial trivial

end BHMVPlanar

end Canon
