import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Colours
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Noetherian.Basic

/-!
# States at a vertex

Up to non-zero scalars the morphisms out of a line of colours into the unit that pass through the
colours are spanned by as many of them as their rank, and these are told apart by as many
morphisms out of the unit. A state of a graph at a level is a colouring of its edges with one such
morphism chosen at each vertex.

## Main statements

* `Canon.exists_dual_family`: independent functionals have a dual family up to a scalar.
* `Canon.Skein.SkeinColours.exists_vertexBasis`: the morphisms at a vertex and those dual to them.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

/-- Over a domain a family of linearly independent functionals has a dual family up to a non-zero
scalar. -/
theorem exists_dual_family {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] {l : ι → M →ₗ[R] R} (hl : LinearIndependent R l) :
    ∃ c : R, c ≠ 0 ∧ ∃ m : ι → M, ∀ i j, l i (m j) = if i = j then c else 0 := by
  let K := FractionRing R
  let T : Set (ι → K) := Set.range fun x i => algebraMap R K (l i x)
  have hT : Submodule.span K T = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hφT⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    obtain ⟨⟨c, hc⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
      Finset.univ fun i => φ (Pi.single i 1)
    choose a ha using fun i => hint i (Finset.mem_univ i)
    have ha0 : ∀ i, a i = 0 := by
      refine Fintype.linearIndependent_iff.1 hl a (LinearMap.ext fun x => ?_)
      have hx : φ (fun i => algebraMap R K (l i x)) = 0 := by
        have h : φ (fun i => algebraMap R K (l i x)) ∈ Submodule.map φ (Submodule.span K T) :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rwa [hφT, Submodule.mem_bot] at h
      apply IsFractionRing.injective R K
      rw [LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero]
      calc ∑ i, algebraMap R K ((a i • l i) x)
          = algebraMap R K c * φ (fun i => algebraMap R K (l i x)) := by
            rw [pi_eq_sum_univ' (fun i => algebraMap R K (l i x)), map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, ha i, Algebra.smul_def,
              smul_eq_mul]
            ring
        _ = 0 := by rw [hx, mul_zero]
    refine hφ (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    have h := (ha i).symm
    rw [ha0 i, map_zero, Algebra.smul_def] at h
    simpa [nonZeroDivisors.ne_zero hc] using h
  choose n f g hfg using fun j : ι =>
    Submodule.mem_span_set'.1 (hT.symm ▸ Submodule.mem_top : (Pi.single j 1 : ι → K) ∈ _)
  obtain ⟨⟨c, hc⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ
    fun p : Σ j, Fin (n j) => f p.1 p.2
  choose a ha using fun p => hint p (Finset.mem_univ p)
  choose x hx using fun j k => (g j k).2
  refine ⟨c, nonZeroDivisors.ne_zero hc, fun j => ∑ k, a ⟨j, k⟩ • x j k, fun i j => ?_⟩
  apply IsFractionRing.injective R K
  have h := congrFun (hfg j) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [map_sum, map_sum]
  calc ∑ k, algebraMap R K (l i (a ⟨j, k⟩ • x j k))
      = algebraMap R K c * (Pi.single j 1 : ι → K) i := by
        rw [← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, map_mul, ha ⟨j, k⟩, Algebra.smul_def, ← congrFun (hx j k) i]
        ring
    _ = algebraMap R K (if i = j then c else 0) := by
        rcases eq_or_ne i j with rfl | h <;> simp [*]

namespace Skein

universe w v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Preadditive V]
  {R : Type w} [CommRing R] [IsDomain R] [Linear R V] [BraidedCategory V] [RibbonCategory V]

namespace SkeinColours

variable (C : SkeinColours V R)

/-- The object of a line of coloured ends. -/
abbrev lineObject (s : List (C.Colour × Bool)) : V := endsObject id (s.map (Prod.map C.obj id))

/-- The morphisms into the unit that pass through the colours of a line of ends. -/
def invariants (s : List (C.Colour × Bool)) : Submodule R (C.lineObject s ⟶ 𝟙_ V) :=
  LinearMap.range (Linear.leftComp R (𝟙_ V) (endsProj C.proj s))

omit [IsDomain R] in
theorem endsProj_comp_mem (s : List (C.Colour × Bool)) (g : C.lineObject s ⟶ 𝟙_ V) :
    endsProj C.proj s ≫ g ∈ C.invariants s := ⟨g, rfl⟩

/-- As many morphisms as their rank span those through the colours up to non-zero scalars, and
morphisms out of the unit tell them apart. -/
theorem exists_vertexBasis [IsNoetherianRing R] (s : List (C.Colour × Bool)) :
    ∃ (ψ : Fin (endsRank R C.proj s) → (C.lineObject s ⟶ 𝟙_ V))
      (φ : Fin (endsRank R C.proj s) → (𝟙_ V ⟶ C.lineObject s)) (c : R),
      c ≠ 0 ∧ (∀ j, ψ j ∈ C.invariants s) ∧
      (∀ g ∈ C.invariants s, ∃ r : R, r ≠ 0 ∧ r • g ∈ Submodule.span R (Set.range ψ)) ∧
      ∀ i j, φ j ≫ ψ i = if i = j then c • 𝟙 _ else 0 := by
  classical
  have := C.finite_hom (C.lineObject s) (𝟙_ V)
  have := C.finite_hom (𝟙_ V) (𝟙_ V)
  have : Module.Finite R (C.invariants s) := Module.Finite.of_fg (IsNoetherian.noetherian _)
  obtain ⟨b, hb⟩ : ∃ b : Fin (endsRank R C.proj s) → C.invariants s, LinearIndependent R b :=
    exists_linearIndependent_of_le_finrank le_rfl
  -- pairing with morphisms out of the unit, read in `R`
  let e : R ≃ₗ[R] (𝟙_ V ⟶ 𝟙_ V) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (𝟙 _)) C.scalar_bijective
  let P : C.invariants s →ₗ[R] (𝟙_ V ⟶ C.lineObject s) →ₗ[R] R :=
    LinearMap.mk₂ R (fun g φ => e.symm (φ ≫ g.1)) (fun g g' φ => by simp)
      (fun r g φ => by simp) (fun g φ φ' => by simp) (fun r g φ => by simp)
  have hPl : LinearIndependent R (P ∘ b) := hb.map' P (LinearMap.ker_eq_bot.2
    ((injective_iff_map_eq_zero P).2 fun g hg => by
      by_contra hne
      obtain ⟨φ, hφ⟩ := C.exists_pairing g.1 fun h => hne (Subtype.ext h)
      exact hφ (e.symm.injective ((LinearMap.congr_fun hg φ).trans (map_zero _).symm))))
  obtain ⟨c, hc, φ, hφ⟩ := exists_dual_family hPl
  refine ⟨fun j => (b j).1, φ, c, hc, fun j => (b j).2, fun g hg => ?_, fun i j => ?_⟩
  · have hdep : ¬ LinearIndependent R (Fin.cons ⟨g, hg⟩ b : Fin _ → C.invariants s) := fun h => by
      have hle := h.fintype_card_le_finrank
      rw [Fintype.card_fin] at hle
      exact absurd hle (not_le.2 (Nat.lt_succ_self _))
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨a, ha, i, hi⟩ := hdep
    rw [Fin.sum_univ_succ] at ha
    simp only [Fin.cons_zero, Fin.cons_succ] at ha
    have h0 : a 0 ≠ 0 := fun h => by
      rw [h, zero_smul, zero_add] at ha
      refine hi ?_
      cases i using Fin.cases with
      | zero => exact h
      | succ k => exact Fintype.linearIndependent_iff.1 hb _ ha k
    refine ⟨a 0, h0, ?_⟩
    refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨fun k => -a k.succ, ?_⟩
    have h := congrArg Subtype.val ha
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Submodule.coe_zero] at h
    rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
    simp [neg_smul]
  · have h := congrArg e (hφ i j)
    simp only [Function.comp_apply, P, LinearMap.mk₂_apply, e.apply_symm_apply] at h
    rw [h]
    split_ifs
    · rfl
    · exact map_zero e

open Classical in
/-- The states of a graph at a level: a colour of the level on each edge and at each vertex a
member of the chosen family of its line of colours. -/
abbrev State {Vertex Edge : Type} (ends : Vertex → List (Edge × Bool)) (N : ℕ) : Type :=
  Σ c : Edge → C.colours N, ∀ v, Fin
      (endsRank R C.proj ((ends v).map fun a => ((c a.1 : C.Colour), a.2)))

omit [IsDomain R] in
/-- The states are counted by `graphStateCount`. -/
theorem card_state {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge] [DecidableEq Edge]
    [DecidableEq Vertex] (ends : Vertex → List (Edge × Bool)) (N : ℕ) :
    Nat.card (C.State ends N) = graphStateCount R C.proj C.colours ends N := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, graphStateCount]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun c _ => ?_
  rw [Fintype.card_pi]
  simp

end SkeinColours

end Skein

end Canon

end
