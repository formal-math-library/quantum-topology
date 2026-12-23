/-
Bands for the letters of the model from one band of the surface.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.BaseBand
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.MarkedFamily
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SurfaceSmoothing

/-!
# Bands for the letters

A band of a surface with boundary whose twist acts in a marking as the twist of the first curve of
the model gives, moved by representatives of the stabiliser of the surface word and carried into a
closed surface by a smooth embedding, a band for every letter of the model.  If a path joins the
sides of the band off its middle strip, the classes of the marked generators are not all zero.

## Main results

* `StableMappingClass.BaseBand.exists_bandSystem`: bands for the letters, whose twists are the
  extensions of diffeomorphisms acting as the letters;
* `StableMappingClass.BaseBand.exists_markedFamily_ne_zero`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval


namespace StableMappingClass

open StableMappingClass.Torelli (HandleFree)

open BirmanCraggs
open Surface (diffeoGroup Mod)
open Surface.Johnson (wordStabilizer expo)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S} {g : ℕ} [NeZero g]

namespace BaseBand

variable {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {μ : FundamentalGroup S x₀ ≃* HandleFree g}
  (B : BaseBand o hx₀ μ)

include B in
/-- The powers of the twist are the twists in the corresponding senses. -/
theorem coe_twist_zpow (ε : ℤˣ) (z : S) :
    ((B.twist ^ (ε : ℤ) : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) z =
      Canon.Band.twist B.band ((B.sign * ε : ℤˣ) : ℤ) z := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using B.twist_eq z
  · refine (B.twist : S ≃ₜ S).injective ?_
    rw [B.twist_eq (Canon.Band.twist B.band _ z), ← Canon.Band.twist_add B.isAnnularBand]
    simp [Canon.Band.twist_zero B.isAnnularBand]

end BaseBand

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- An extension along an embedding moved by a homeomorphism is that of the conjugate. -/
theorem extendFun_comp_homeomorph {F : Type*} {i : S → F} (hi : Injective i) (f : S ≃ₜ S)
    (φ : S → S) : extendFun (i ∘ f) φ = extendFun i (f ∘ φ ∘ f.symm) := funext fun y => by
  by_cases hy : y ∈ range i
  · obtain ⟨s, rfl⟩ := hy
    obtain ⟨t, rfl⟩ := f.surjective s
    rw [extendFun_apply hi, show i (f t) = (i ∘ f) t from rfl,
      extendFun_apply (hi.comp f.injective)]
    simp
  · rw [extendFun_of_notMem _ hy, extendFun_of_notMem]
    rwa [f.surjective.range_comp]

/-- A member of the group of diffeomorphisms has bijective differentials. -/
theorem bijective_mfderiv_diffeoGroup (f : diffeoGroup o (∅ : Set S)) (x : S) :
    Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f : S ≃ₜ S) x) := by
  have hf := (Surface.contMDiff_of_mem_diffeoGroup f.2).mdifferentiableAt (x := x) (by simp)
  have hg := (Surface.contMDiff_symm_of_mem_diffeoGroup f.2).mdifferentiableAt
    (x := (f : S ≃ₜ S) x) (by simp)
  refine Manifold.bijective_mfderiv_of_injective fun v w hvw => ?_
  have hc := mfderiv_comp x hg hf
  rw [(f : S ≃ₜ S).symm_comp_self, mfderiv_id] at hc
  have := congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f : S ≃ₜ S).symm ((f : S ≃ₜ S) x)) hvw
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hc] at this

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [NeZero g] in
/-- The class of a based loop moved by a map is its class along the composite. -/
theorem markedClass_mapOfEq (i : C(S, F)) (f : C(S, S)) (hf : f x₀ = x₀)
    (a : FundamentalGroup S x₀) :
    markedClass i x₀ (FundamentalGroup.mapOfEq f hf a) = markedClass (i.comp f) x₀ a := by
  induction a using Quotient.inductionOn with | _ p =>
  refine (congrArg (markedClass i x₀) (FundamentalGroup.mapOfEq_apply f hf _)).trans ?_
  show Multiplicative.ofAdd (pathLatticeClass i ((p.map f.continuous).cast hf.symm hf.symm)) =
    Multiplicative.ofAdd (pathLatticeClass (i.comp f) p)
  exact congrArg Multiplicative.ofAdd (Subtype.ext rfl)

namespace BaseBand

variable {g' : ℕ} {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {μ : FundamentalGroup S x₀ ≃* HandleFree g}
  (B : BaseBand o hx₀ μ) {i : C(S, Surface.standard g')}

include B in
/-- **Bands for the letters.**  If the marked action reaches every automorphism fixing the surface
word, the images of the band give a band system along a smooth embedding. -/
theorem exists_bandSystem (hi : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i) (hinj : Injective i)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x))
    (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range) :
    ∃ R : BandSystem i μ, ∀ l : MulAut (HandleFree g) × ℤˣ, l.1 ∈ wordStabilizer g →
      ∃ f : diffeoGroup o (∅ : Set S), markedAction hx₀ μ (QuotientGroup.mk f) = letterAut l ∧
        ⇑(R.band l).twist = extendFun i (f : S ≃ₜ S) := by
  classical
  have hex : ∀ h : MulAut (HandleFree g), ∃ f : diffeoGroup o (∅ : Set S),
      h ∈ wordStabilizer g → markedAction hx₀ μ (QuotientGroup.mk f) = h := fun h => by
    by_cases hh : h ∈ wordStabilizer g
    · obtain ⟨φ, hφ⟩ := honto hh
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
      exact ⟨f, fun _ => hφ⟩
    · exact ⟨1, fun h' => absurd h' hh⟩
  choose f hf using hex
  have hband : ∀ l : MulAut (HandleFree g) × ℤˣ,
      Canon.IsAnnularBand (𝓡 2) ((i ∘ (f l.1 : S ≃ₜ S)) ∘ B.band) := fun l => by
    have hfs := Surface.contMDiff_of_mem_diffeoGroup (f l.1).2
    refine isAnnularBand_comp (hi.comp hfs) (hinj.comp (f l.1 : S ≃ₜ S).injective) (fun x => ?_)
      B.isAnnularBand
    rw [mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hfs.mdifferentiableAt (by simp))]
    exact (hbij _).comp (bijective_mfderiv_diffeoGroup _ x)
  let band : MulAut (HandleFree g) × ℤˣ → Canon.SignedBand (Surface.standard g') :=
    fun l => ⟨_, hband l, B.sign * l.2⟩
  let conj : MulAut (HandleFree g) × ℤˣ → diffeoGroup o (∅ : Set S) := fun l =>
    f l.1 * B.twist ^ (l.2 : ℤ) * (f l.1)⁻¹
  have hext : ∀ l, ⇑(band l).twist = extendFun i (conj l : S ≃ₜ S) := fun l => by
    have hfs := Surface.contMDiff_of_mem_diffeoGroup (f l.1).2
    show Canon.Band.twist _ _ = _
    rw [← extendFun_twist (hi.comp hfs) (hinj.comp (f l.1 : S ≃ₜ S).injective) (fun x => by
      rw [mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hfs.mdifferentiableAt (by simp))]
      exact (hbij _).comp (bijective_mfderiv_diffeoGroup _ x)) B.isAnnularBand,
      extendFun_comp_homeomorph hinj]
    congr 1
    funext z
    exact congrArg (f l.1 : S ≃ₜ S) (B.coe_twist_zpow l.2 _).symm
  have hconj : ∀ l : MulAut (HandleFree g) × ℤˣ, l.1 ∈ wordStabilizer g →
      markedAction hx₀ μ (QuotientGroup.mk (conj l)) = letterAut l := fun l hl => by
    simp only [conj, letterAut, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow,
      map_mul, map_inv, map_zpow, hf _ hl, B.markedAction_twist]
  refine ⟨⟨band, fun l hl => ?_, fun l hl v => ?_⟩, fun l hl => ⟨conj l, hconj l hl, hext l⟩⟩
  · -- the core
    let fC : C(S, S) := ((f l.1 : S ≃ₜ S) : C(S, S))
    have hγ : IsLoop fun t : ℝ => B.band (t, 0) :=
      ⟨B.isAnnularBand.contMDiff.continuous.comp (continuous_id.prodMk continuous_const),
        fun t => B.isAnnularBand.periodic t 0⟩
    have hfx : fC x₀ = x₀ := (f l.1).2.1.2 x₀ hx₀
    have h := markedClass_eq_sum i μ
      (FundamentalGroup.mapOfEq fC hfx (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((B.path.trans B.core).trans B.path.symm))))
    rw [markedClass_mapOfEq, markedClass_conj (i.comp fC) hγ B.path B.core B.core_apply,
      toAdd_ofAdd, ← markedAction_mk_apply (o := o) hx₀ μ (f l.1), hf _ hl,
      ← Johnson.homAction_expo, B.expo_core, ← Surface.Johnson.expo_of,
      Johnson.homAction_expo] at h
    refine (show (coreLoop (band l)).latticeClass = (hγ.map (i.comp fC).continuous).latticeClass
      from Subtype.ext rfl).trans (h.trans (congrArg (markedSum i μ) (funext fun x => ?_)))
    rw [classOf, baseClass, Matrix.mulVec_single_one, Matrix.col_apply, actMatrix_apply]
  · refine pushClass_markedSum i μ ((conj l : S ≃ₜ S) : C(S, S)) ((conj l).2.1.2 x₀ hx₀) _
      (fun s => ?_) (letterAut l) (fun a => ?_) v
    · show (band l).twist (i s) = _
      rw [hext, extendFun_apply hinj]
      rfl
    · rw [← markedAction_mk_apply (o := o) hx₀ μ, hconj l hl]

include B in
/-- The marked generators do not all have class zero. -/
theorem exists_markedFamily_ne_zero (hi : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i) (hinj : Injective i)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x)) :
    ∃ y, markedFamily i μ y ≠ 0 := by
  by_contra hall
  push Not at hall
  let b : Canon.SignedBand (Surface.standard g') :=
    ⟨i ∘ B.band, isAnnularBand_comp hi hinj hbij B.isAnnularBand, 1⟩
  let h : C(S, AddCircle (1 : ℝ)) := (bandTurn b).comp i
  have hc : Continuous B.band := B.isAnnularBand.contMDiff.continuous
  let up : Path (B.band (0, -1)) (B.band (0, 1)) :=
    ⟨⟨fun t : I => B.band (0, 2 * (t : ℝ) - 1), by fun_prop⟩, by simp, by norm_num⟩
  let down : Path (B.band (0, 0)) (B.band (0, -1)) :=
    ⟨⟨fun t : I => B.band (0, -(t : ℝ)), by fun_prop⟩, by simp, by simp⟩
  have hup : turnAlong h up = 1 := by
    rw [turnAlong, Canon.pathTurn_eq (h.continuous.comp up.continuous_extend)
      (θ := fun t => Canon.Band.step (2 * t - 1))
      (Canon.Band.contDiff_step.continuous.comp (by fun_prop)).continuousOn fun t ht => ?_]
    · norm_num [Canon.Band.step, Real.smoothTransition.one_of_one_le,
        Real.smoothTransition.zero_of_nonpos]
    · rw [comp_apply, Path.extend_apply _ ht]
      exact (bandTurn_band b (0, 2 * t - 1)).symm
  have hdown : turnAlong h B.crossing = 0 := by
    have hzero : ∀ t : ℝ, h (B.crossing.extend t) = 0 := fun t => by
      by_cases ht : i (B.crossing.extend t) ∈ range b.band
      · obtain ⟨q, hq⟩ := ht
        show bandTurn b (i _) = 0
        rw [← hq, bandTurn_band]
        refine coe_step_eq_zero fun hs => ?_
        exact B.crossing_notMem _ ⟨q, ⟨trivial, hs⟩, hinj hq⟩
      · exact bandTurn_of_notMem b ht
    rw [turnAlong, Canon.pathTurn_eq (h.continuous.comp B.crossing.continuous_extend)
      (θ := fun _ => 0) continuousOn_const fun t _ => by simp [hzero]]
    simp
  let q := B.path.trans down
  let P := (q.trans (up.trans B.crossing)).trans q.symm
  have hzero : pathLatticeClass i P = 0 := by
    have := markedClass_eq_sum i μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))
    rw [markedClass_mk, toAdd_ofAdd] at this
    rw [this, markedSum_apply]
    simp [hall]
  have key := cast_pathLatticeClass i P (bandTurn b)
  rw [hzero, turnAlong_trans, turnAlong_trans, turnAlong_symm, turnAlong_trans _ up, hup,
    hdown] at key
  simp at key

end BaseBand

end StableMappingClass
