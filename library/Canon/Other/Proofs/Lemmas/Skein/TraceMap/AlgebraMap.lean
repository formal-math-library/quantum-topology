import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence
import Canon.Other.Proofs.Skein.ClassicalShadow
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.TraceHom

/-!
# The trace homomorphisms of skein algebras at `A = -1`

For a representation of the fundamental group of a surface the product of the negated traces of
the projected components is a character of the skein algebra at `A = -1`, since stacking does not
change the projections. Together these characters give an algebra map to the coordinate ring of
the character variety; each of them is a representation with that character as classical shadow.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups

namespace Canon

open CharacterVariety Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [PathConnectedSpace F] {x : F}
  {R : Type*} [CommRing R]

namespace Skein

instance : PathConnectedSpace openUnitInterval :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩)

/-- The projection of a thickening to the manifold. -/
def thickeningProjection (F : Type*) [TopologicalSpace F] : C(F × openUnitInterval, F) :=
  ⟨Prod.fst, continuous_fst⟩

omit [FiniteDimensional ℝ E] [T2Space F] [PathConnectedSpace F] in
lemma thickeningProjection_base : thickeningProjection F (x, middleHeight) = x := rfl

variable (ρ : FundamentalGroup F x →* SL(2, R))

/-- A representation of the fundamental group of a manifold pulled back to its thickening. -/
abbrev thickenedRepresentation : FundamentalGroup (F × openUnitInterval) (x, middleHeight) →*
    SL(2, R) :=
  ρ.comp (FundamentalGroup.mapOfEq (thickeningProjection F) thickeningProjection_base)

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- The trace of a stack is the product of the traces. -/
theorem linkTrace_stack (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    linkTrace (thickenedRepresentation ρ) (L.stack K) =
      linkTrace (thickenedRepresentation ρ) L * linkTrace (thickenedRepresentation ρ) K := by
  rw [thickenedRepresentation, linkTrace_comp, linkTrace_comp, linkTrace_comp]
  refine (Fin.prod_univ_add _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine Finset.prod_congr rfl fun i _ => congrArg (fun c => -loopTrace ρ c) ?_
    ext t
    refine (congrArg (fun b : ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) =>
      (b t).proj.1) (Fin.append_left _ _ i)).trans ?_
    rfl
  · refine Finset.prod_congr rfl fun i _ => congrArg (fun c => -loopTrace ρ c) ?_
    ext t
    refine (congrArg (fun b : ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) =>
      (b t).proj.1) (Fin.append_right _ _ i)).trans ?_
    rfl

/-- The character of the skein algebra at `A = -1` given by a representation: a link goes to the
product over its components of the negated traces of the projected curves. -/
def traceHom (o : ManifoldOrientation I F) {S : Type*} [CommRing S] [Algebra S R] :
    SkeinAlgebra o S (-1) →ₐ[S] R :=
  let f : SkeinAlgebra o S (-1) →ₗ[S] R :=
    traceForm (thickenedRepresentation ρ) (thickeningOrientation o)
  have hf : ∀ L, f (SkeinAlgebra.mk o S (-1) L) = linkTrace (thickenedRepresentation ρ) L :=
    fun L => traceForm_mk _ (thickeningOrientation o) L
  AlgHom.ofLinearMap f ((hf _).trans (Fin.prod_univ_zero _)) fun u v => by
    induction u using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [add_mul, ha, hb]
    | hmk r L =>
    induction v using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hmk s K => simp [SkeinAlgebra.mk_mul_mk, hf, linkTrace_stack]

theorem traceHom_mk (o : ManifoldOrientation I F) {S : Type*} [CommRing S] [Algebra S R]
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (g : Fin L.numComponents → FundamentalGroup F x)
    (hg : ∀ i, LoopRepresents (fun t => (L.curve i t).1) (g i)) :
    traceHom ρ o (SkeinAlgebra.mk o S (-1) L) = ∏ i, -slTrace (ρ (g i)) := by
  refine (traceForm_mk (thickenedRepresentation ρ) (thickeningOrientation o) L).trans
      ((linkTrace_comp ..).trans ?_)
  exact Finset.prod_congr rfl fun i _ => congrArg Neg.neg
    (trace_eq_loopTrace (c := (thickeningProjection F).comp (curveMap L i)) (hg i)).symm

end Skein

namespace SkeinAlgebra

variable (o : ManifoldOrientation I F) (x)

/-- The skein algebra at `A = -1` maps to the coordinate ring of the character variety of the
fundamental group, a link going to the product of the negated trace functions of its projected
components. -/
theorem exists_coordinateRingAlgHom :
    ∃ Φ : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] coordinateRing (FundamentalGroup F x),
      ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
        (g : Fin L.numComponents → FundamentalGroup F x),
        (∀ i, LoopRepresents (fun t => (L.curve i t).1) (g i)) →
          ∀ χ, (Φ (mk o ℂ (-1) L)).1 χ = ∏ i, -traceFunction _ (g i) χ := by
  let v : characterVariety (FundamentalGroup F x) → FundamentalGroup F x →* SL(2, ℂ) :=
    fun χ => χ.2.choose
  let f : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterVariety (FundamentalGroup F x) → ℂ :=
    AlgHom.pi fun χ => traceHom (v χ) o
  have key : ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
      (g : Fin L.numComponents → FundamentalGroup F x),
      (∀ i, LoopRepresents (fun t => (L.curve i t).1) (g i)) →
        f (mk o ℂ (-1) L) = ∏ i, -traceFunction (FundamentalGroup F x) (g i) := by
    intro L g hg
    funext χ
    rw [Finset.prod_apply]
    exact (traceHom_mk (v χ) o L g hg).trans
      (Finset.prod_congr rfl fun i _ => congrArg Neg.neg (congrFun χ.2.choose_spec (g i)))
  refine ⟨f.codRestrict _ fun u => ?_,
    fun L g hg χ => (congrFun (key L g hg) χ).trans (Finset.prod_apply _ _ _)⟩
  induction u using induction_on with
  | h0 => simp
  | hadd u v hu hv => rw [map_add]; exact add_mem hu hv
  | hmk c L =>
    have hg : ∀ i, ∃ g : FundamentalGroup F x, LoopRepresents (fun t => (L.curve i t).1) g :=
      fun i => exists_loopRepresents ((thickeningProjection F).comp (curveMap L i))
        ((isCircuit_curveMap L i).periodic.comp Prod.fst) x
    choose g hg using hg
    rw [map_smul, key L g hg]
    exact (coordinateRing _).smul_mem
      (prod_mem fun i _ => neg_mem (Algebra.subset_adjoin ⟨g i, rfl⟩)) c

/-- Every point of the character variety gives a character of the skein algebra at `A = -1`, a
link going to the product of the negated values on its projected components. -/
theorem exists_characterAlgHom (r : characterVariety (FundamentalGroup F x)) :
    ∃ φ : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] ℂ,
      ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
        (g : Fin L.numComponents → FundamentalGroup F x),
        (∀ i, LoopRepresents (fun t => (L.curve i t).1) (g i)) →
          φ (mk o ℂ (-1) L) = ∏ i, -traceFunction _ (g i) r := by
  obtain ⟨Φ, hΦ⟩ := exists_coordinateRingAlgHom x o
  exact ⟨((Pi.evalAlgHom ℂ (fun _ => ℂ) r).comp (coordinateRing _).val).comp Φ,
    fun L g hg => hΦ L g hg r⟩

/-- The skein algebra of a surface at `A = -1` has a trace homomorphism. -/
theorem exists_isTraceHom (hE : Module.finrank ℝ E = 2) :
    ∃ e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] coordinateRing (FundamentalGroup F x),
      IsTraceHom x e := by
  obtain ⟨Φ, hΦ⟩ := exists_coordinateRingAlgHom x o
  exact ⟨Φ, hE, inferInstance, .inl ⟨rfl, fun γ g hg => funext fun χ =>
    (hΦ γ.flatLift (fun _ => g) (fun _ => hg) χ).trans (Fin.prod_univ_one _)⟩⟩

variable {x}

/-- Every point of the character variety is the classical shadow of a representation of the skein
algebra at `A = -1`. -/
theorem exists_isClassicalShadow (r : characterVariety (FundamentalGroup F x)) :
    ∃ ρ : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] Module.End ℂ ℂ, IsClassicalShadow ρ r := by
  obtain ⟨φ, hφ⟩ := exists_characterAlgHom x o r
  refine ⟨(Algebra.ofId ℂ (Module.End ℂ ℂ)).comp φ, fun γ g hg => ?_⟩
  have h : φ (mk o ℂ (-1) γ.flatLift) = -traceFunction _ g r :=
    (hφ γ.flatLift (fun _ => g) (fun _ => hg)).trans (Fin.prod_univ_one _)
  simp [orderOf_one, h, Algebra.algebraMap_eq_smul_one]

end SkeinAlgebra

end Canon
