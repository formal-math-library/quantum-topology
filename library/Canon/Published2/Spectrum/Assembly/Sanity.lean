import Canon.Published2.Spectrum.Assembly

/-!
# Tests for the assembly map

In the level zero the assembly map is a bijection: it undoes the identification of `Ω^∞ E` with
`Ω^∞ (E ∧ ⟨1⟩)`.  It is natural in the spectrum.
-/

namespace Published2.Spectrum

open CategoryTheory HigherCat CobordismProgram SequentialSpectrum
open Published2.SpectrumFamilies Published2.SpherePoints

/-- In the level zero the assembly map sends the simplex of `Ω^∞ (E ∧ ⟨1⟩)` that corresponds to a simplex
of `Ω^∞ E` to this simplex. -/
theorem assembly_app_zero {E : SequentialSpectrum.{0}} {k : SimplexCategoryᵒᵖ}
    (a : (infiniteLoop.obj E).obj k) :
    ((assembly E).app 0).app k (Quot.mk _ (some ((infiniteLoop.map (oneCopy E)).app k a))) = a := by
  obtain ⟨q, γ, rfl⟩ := exists_eq_ι_infiniteLoop a
  exact (congrArg (diagonal _ k) ((infiniteLoop_map_map _ _ _).trans (infiniteLoop_map_ι _ γ))).trans
    (diagonal_ι _ _ _)

variable {E E' : SequentialSpectrum.{0}}

/-- Every simplex of the infinite loop space of the wedge of one copy of `E` comes from one of that of
`E`. -/
theorem exists_oneCopy_eq {k : SimplexCategoryᵒᵖ}
    (a : ((infiniteLoopGamma E).obj ((1 : ℕ) : SegalGamma)).obj k) :
    ∃ b, (infiniteLoop.map (oneCopy E)).app k b = a := by
  let p : (smashFiniteSet E).obj ((1 : ℕ) : SegalGamma) ⟶ E := wedgeDesc fun _ : Fin 1 => 𝟙 E
  have h : p ≫ oneCopy E = 𝟙 _ := hom_ext fun _ => Quot.ind fun (x, i) => by
    induction i using Fin.cases with
    | zero => exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
    | succ i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  refine ⟨(infiniteLoop.map p).app k a, (infiniteLoop_map_map _ _ _).trans ?_⟩
  rw [h, infiniteLoop.map_id]
  rfl

/-- Every simplex of the level zero of the spectrum of the Γ-space comes from one of `Ω^∞ E`. -/
theorem exists_mk_oneCopy_eq {k : SimplexCategoryᵒᵖ}
    (z : ((deloopingSpectrumSSet (infiniteLoopGamma E)).X 0).obj k) :
    ∃ b, Quot.mk _ (some ((infiniteLoop.map (oneCopy E)).app k b)) = z := by
  obtain ⟨_ | a⟩ := z
  · let x : ((infiniteLoopGamma E).obj ((0 : ℕ) : SegalGamma)).obj k :=
      (Limits.colimit.ι (loopSystem _) 0).app k
        ((TopCat.toSSetObjEquiv (loopStage _ 0) k).symm (.const _ GenLoop.const))
    obtain ⟨b, hb⟩ := exists_oneCopy_eq (((infiniteLoopGamma E).map (fromZero (1 : ℕ))).app k x)
    exact ⟨b, Quot.sound ⟨rfl, x, congrArg some hb⟩⟩
  · obtain ⟨b, rfl⟩ := exists_oneCopy_eq a
    exact ⟨b, rfl⟩

/-- In the level zero the assembly map is an isomorphism. -/
theorem isIso_assembly_app_zero : IsIso ((assembly E).app 0) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  refine ⟨fun z z' h => ?_, fun a => ⟨_, assembly_app_zero a⟩⟩
  obtain ⟨b, rfl⟩ := exists_mk_oneCopy_eq z
  obtain ⟨b', rfl⟩ := exists_mk_oneCopy_eq z'
  rw [(assembly_app_zero b).symm.trans (h.trans (assembly_app_zero b'))]

/-- The points of the smash products with spheres are natural in the spectrum. -/
theorem pointAt_naturality (f : E ⟶ E') {k : SimplexCategoryᵒᵖ} (t : Simplex k) {q : ℕ}
    (x : E.space q) : ∀ (n : ℕ) (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)),
      pointAt E' n a t (Hom.app f q x) = Hom.app ((sphereSmash n).map f) q (pointAt E n a t x)
  | 0, a => by
    induction a using Fin.cases with
    | zero => exact (f.app_base q).symm
    | succ i => rfl
  | n + 1, a => by
    let a : Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1) := a
    refine (pointAt_succ a).trans (Eq.trans ?_ (congrArg _ (pointAt_succ a).symm))
    rw [pointAt_naturality f t x n]
    rfl

/-- The assembly map is natural in the spectrum. -/
theorem assembly_naturality (f : E ⟶ E') (g : infiniteLoopGamma E ⟶ infiniteLoopGamma E')
    (hg : ∀ m : ℕ, g.app (m : SegalGamma) = infiniteLoop.map (smashPairMap (Fin (m + 1)) {0} f 0)) :
    deloopingSpectrumSSet.map g ≫ assembly E' = assembly E ≫ sphereLevels.map f := by
  have h (n : ℕ) (k : SimplexCategoryᵒᵖ) :
      smashPairMap (Fin ((show ℕ from (sphereIndex n).obj k) + 1)) {0} f 0 ≫ points E' n k =
        points E n k ≫ familiesMap ((sphereSmash n).map f) :=
    hom_ext fun _ => Quot.ind fun (x, a) => ContinuousMap.ext fun t => pointAt_naturality f t x n a
  refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
  ext k ⟨_ | a⟩
  · exact (congrArg (fun u => u.app k PUnit.unit) ((sphereLevels.map f).base n)).symm
  · refine (congrArg (diagonal _ k) ?_).trans (diagonal_map ((sphereSmash n).map f) _)
    refine (congrArg (fun u => (infiniteLoop.map (points E' n k)).app k (u.app k a))
      (hg ((sphereIndex n).obj k))).trans ?_
    exact (infiniteLoop_map_map _ _ _).trans ((congrArg (fun f => (infiniteLoop.map f).app k a)
      (h n k)).trans (infiniteLoop_map_map _ _ _).symm)

end Published2.Spectrum
