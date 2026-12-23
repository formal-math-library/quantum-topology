import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstructionTrace
import Canon.Other.Proofs.Subfactor.StandardInvariant

/-!
# Uniqueness of the Jones tower

Two basic constructions of the same subfactor are identified through their representations on
`L²(M)`, and both traces are the state of a right frame, so the identification preserves the trace.
Hence any two Jones towers of a subfactor are isomorphic level by level.

## Main results

* `Canon.Subfactor.JonesTower.exists_equiv`
* `Canon.Subfactor.JonesTower.exists_equiv_proj`
* `Canon.Subfactor.JonesTower.finite_vertices_of_finite`
-/

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- Two II₁ models of the basic construction are isomorphic by a trace-preserving isomorphism
over `M` that matches the Jones projections. -/
theorem IsBasicConstruction.exists_equiv {N : Subfactor M} {P Q : Type u} [CStarAlgebra P]
    [FiniteVonNeumannAlgebra P] [IIOneFactor P] [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q]
    [IIOneFactor Q] {ι : M →⋆ₐ[ℂ] P} {e : P} (hP : N.IsBasicConstruction ι e)
    (hι : ∀ x, tr (ι x) = tr x) {N₁ : Subfactor P} (hN₁ : (N₁ : Set P) = Set.range ι)
    {κ : M →⋆ₐ[ℂ] Q} {f : Q} (hQ : N.IsBasicConstruction κ f) (hκ : ∀ x, tr (κ x) = tr x)
    {N₂ : Subfactor Q} (hN₂ : (N₂ : Set Q) = Set.range κ) :
    ∃ θ : P ≃⋆ₐ[ℂ] Q, (∀ x, θ (ι x) = κ x) ∧ θ e = f ∧ ∀ w, tr (θ w) = tr w := by
  obtain ⟨φ, hφ, hφr, hφι, hφe⟩ := id hP
  obtain ⟨ψ, hψ, hψr, hψκ, hψf⟩ := id hQ
  have hex : ∀ w, ∃ z, ψ z = φ w := fun w => by
    have hw : φ w ∈ Set.range φ := ⟨w, rfl⟩
    rw [hφr, ← hψr] at hw
    exact hw
  choose g hg using hex
  have hsurj : Function.Surjective g := fun z => by
    have hz : ψ z ∈ Set.range ψ := ⟨z, rfl⟩
    rw [hψr, ← hφr] at hz
    obtain ⟨w, hw⟩ := hz
    exact ⟨w, hψ ((hg w).trans hw)⟩
  let G : P →⋆ₐ[ℂ] Q :=
    { toFun := g
      map_one' := hψ (by rw [hg, map_one, map_one])
      map_mul' := fun a b => hψ (by rw [hg, map_mul, map_mul, hg, hg])
      map_zero' := hψ (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => hψ (by rw [hg, map_add, map_add, hg, hg])
      commutes' := fun c => hψ (by rw [hg, AlgHomClass.commutes, AlgHomClass.commutes])
      map_star' := fun a => hψ (by rw [hg, map_star, map_star, hg]) }
  refine ⟨StarAlgEquiv.ofBijective G ⟨fun a b hab => hφ ?_, hsurj⟩, fun x => hψ ?_, hψ ?_,
    fun w => ?_⟩
  · rw [← hg, ← hg]
    exact congrArg ψ hab
  · rw [hψκ, ← hφι]
    exact hg _
  · rw [hψf, ← hφe]
    exact hg _
  · obtain ⟨F, -⟩ := N.exists_rightFrame (hP.hasFiniteIndex hι hN₁)
    show tr (g w) = tr w
    rw [hP.tr_eq_state hι hN₁ F hφ hφr hφι hφe, hQ.tr_eq_state hκ hN₂ F hψ hψr hψκ hψf, hg]

namespace JonesTower

variable {N : Subfactor M} (T T' : N.JonesTower)

/-- One step of the identification of two towers. -/
theorem exists_equiv_step {n : ℕ} (θ₀ : T.obj n ≃⋆ₐ[ℂ] T'.obj n)
    (θ₁ : T.obj (n + 1) ≃⋆ₐ[ℂ] T'.obj (n + 1))
    (hincl : ∀ x, θ₁ (T.incl n x) = T'.incl n (θ₀ x)) (htr : ∀ x, tr (θ₁ x) = tr x) :
    ∃ θ₂ : T.obj (n + 2) ≃⋆ₐ[ℂ] T'.obj (n + 2),
      (∀ x, θ₂ (T.incl (n + 1) x) = T'.incl (n + 1) (θ₁ x)) ∧ (∀ w, tr (θ₂ w) = tr w) ∧
        θ₂ (T.proj n) = T'.proj n := by
  have hmem : ∀ x, θ₁ x ∈ T'.sub n ↔ x ∈ T.sub n := fun x => by
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, T.coe_sub, T'.coe_sub]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := EquivLike.surjective θ₀ y
      rw [← hincl] at hy
      exact ⟨y, EquivLike.injective θ₁ hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨θ₀ y, (hincl y).symm⟩
  obtain ⟨θ₂, hι, he, htr₂⟩ := (T.isBasicConstruction n).exists_equiv (T.tr_incl (n + 1))
    (T.coe_sub (n + 1)) ((T'.isBasicConstruction n).comp_equiv θ₁ htr hmem)
    (fun x => (T'.tr_incl (n + 1) _).trans (htr x)) (N₂ := T'.sub (n + 1)) (by
      rw [T'.coe_sub, StarAlgHom.coe_comp, Set.range_comp,
        show Set.range (θ₁ : T.obj (n + 1) →⋆ₐ[ℂ] T'.obj (n + 1)) = Set.univ from
          (EquivLike.surjective θ₁).range_eq, Set.image_univ])
  exact ⟨θ₂, hι, htr₂, he⟩

/-- Consecutive levels of two towers are isomorphic over `N`, compatibly with the inclusion. -/
theorem exists_equiv (n : ℕ) :
    ∃ (θ₀ : T.obj n ≃⋆ₐ[ℂ] T'.obj n) (θ₁ : T.obj (n + 1) ≃⋆ₐ[ℂ] T'.obj (n + 1)),
      (∀ x, θ₁ (T.incl n x) = T'.incl n (θ₀ x)) ∧ (∀ x, tr (θ₁ x) = tr x) ∧
        ∀ a : N, θ₀ (T.inclLE n.zero_le (T.iso₀ a)) = T'.inclLE n.zero_le (T'.iso₀ a) := by
  induction n with
  | zero =>
    refine ⟨T.iso₀.symm.trans T'.iso₀, T.iso₁.symm.trans T'.iso₁, fun x => ?_, fun x => ?_,
      fun a => ?_⟩
    · obtain ⟨a, rfl⟩ := EquivLike.surjective T.iso₀ x
      simp [T.incl_iso₀, T'.incl_iso₀]
    · obtain ⟨y, rfl⟩ := EquivLike.surjective T.iso₁ x
      simp [T.tr_iso₁, T'.tr_iso₁]
    · simp
  | succ n ih =>
    obtain ⟨θ₀, θ₁, hincl, htr, hN⟩ := ih
    obtain ⟨θ₂, hincl₂, htr₂, -⟩ := T.exists_equiv_step T' θ₀ θ₁ hincl htr
    refine ⟨θ₁, θ₂, hincl₂, htr₂, fun a => ?_⟩
    rw [T.inclLE_succ n.zero_le, T'.inclLE_succ n.zero_le, StarAlgHom.comp_apply,
      StarAlgHom.comp_apply, hincl, hN]

/-- At level `n + 2` the identification matches the Jones projections. -/
theorem exists_equiv_proj (n : ℕ) :
    ∃ θ : T.obj (n + 2) ≃⋆ₐ[ℂ] T'.obj (n + 2), θ (T.proj n) = T'.proj n ∧
      ∀ a : N, θ (T.inclLE (Nat.zero_le _) (T.iso₀ a)) =
        T'.inclLE (Nat.zero_le _) (T'.iso₀ a) := by
  obtain ⟨θ₀, θ₁, hincl, htr, hN⟩ := T.exists_equiv T' n
  obtain ⟨θ₂, hincl₂, -, he⟩ := T.exists_equiv_step T' θ₀ θ₁ hincl htr
  refine ⟨θ₂, he, fun a => ?_⟩
  rw [T.inclLE_succ (Nat.zero_le (n + 1)), T'.inclLE_succ (Nat.zero_le (n + 1)),
    T.inclLE_succ n.zero_le, T'.inclLE_succ n.zero_le]
  simp only [StarAlgHom.comp_apply, hincl₂, hincl, hN]

/-- An isomorphism over `N` restricts to the algebras `N′ ∩ M_k`. -/
theorem exists_evenRow_equiv {k : ℕ} (θ : T.obj k ≃⋆ₐ[ℂ] T'.obj k)
    (hθ : ∀ a : N, θ (T.inclLE k.zero_le (T.iso₀ a)) = T'.inclLE k.zero_le (T'.iso₀ a)) :
    ∃ η : T.evenRow k ≃⋆ₐ[ℂ] T'.evenRow k, ∀ x, (η x : T'.obj k) = θ x := by
  have hmem : ∀ x, θ x ∈ T'.higherRelativeCommutant k.zero_le ↔
      x ∈ T.higherRelativeCommutant k.zero_le := fun x => by
    simp only [mem_higherRelativeCommutant_iff]
    constructor <;> intro h a
    · obtain ⟨a, rfl⟩ := EquivLike.surjective T.iso₀ a
      refine EquivLike.injective θ ?_
      rw [map_mul, map_mul, hθ]
      exact h _
    · obtain ⟨a, rfl⟩ := EquivLike.surjective T'.iso₀ a
      rw [← hθ, ← map_mul, ← map_mul, h]
  exact ⟨StarAlgEquiv.ofBijective
    ((((θ : T.obj k →⋆ₐ[ℂ] T'.obj k).comp (T.higherRelativeCommutant k.zero_le).subtype).codRestrict
      _ fun x => (hmem x.1).2 x.2))
    ⟨fun x y h => Subtype.ext (EquivLike.injective θ (congrArg Subtype.val h)), fun y =>
      ⟨⟨θ.symm y, (hmem _).1 (by rw [θ.apply_symm_apply]; exact y.2)⟩,
        Subtype.ext (θ.apply_symm_apply _)⟩⟩, fun x => rfl⟩

end JonesTower

/-- A ⋆-isomorphism preserves minimal projections. -/
theorem IsMinimalProjection.map_equiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B]
    [StarRing B] [Algebra ℂ B] (η : A ≃⋆ₐ[ℂ] B) {p : A} (hp : IsMinimalProjection p) :
    IsMinimalProjection (η p) := by
  refine ⟨hp.1.map η, fun h => hp.2.1 (EquivLike.injective η (h.trans (map_zero η).symm)),
    fun q hq hqp => ?_⟩
  obtain ⟨q, rfl⟩ := EquivLike.surjective η q
  refine (hp.2.2 q ?_ (EquivLike.injective η (by rw [map_mul]; exact hqp))).imp
    (fun h => by rw [h, map_zero]) (fun h => by rw [h])
  simpa using hq.map η.symm

namespace JonesTower

variable {N : Subfactor M} (T T' : N.JonesTower)

/-- The basic ideal of a level is preserved by an isomorphism that matches the Jones
projections. -/
theorem map_mem_basicIdeal {n : ℕ} (η : T.evenRow (n + 2) ≃⋆ₐ[ℂ] T'.evenRow (n + 2))
    (he : η (T.commutantProj n.zero_le) = T'.commutantProj n.zero_le) {x : T.evenRow (n + 2)}
    (hx : x ∈ basicIdeal (A := T.evenRow) (fun k => T.commutantProj (Nat.zero_le k)) (n + 2)) :
    η x ∈ basicIdeal (A := T'.evenRow) (fun k => T'.commutantProj (Nat.zero_le k)) (n + 2) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨a, b⟩, rfl⟩ := h
    exact Submodule.subset_span ⟨(η a, η b), by simp [he]⟩
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- If one tower has a finite principal graph, so has every tower. -/
theorem finite_vertices_of_finite [Finite T.principalGraph.V] :
    Finite T'.principalGraph.V := by
  have hT : Finite (Σ k, Quotient (equivalenceSetoid (A := T.evenRow)
      (fun k => T.commutantProj (Nat.zero_le k)) k)) := ‹_›
  have hη : ∀ k, ∃ η : T'.evenRow k ≃⋆ₐ[ℂ] T.evenRow k,
      ∀ x ∈ basicIdeal (A := T.evenRow) (fun k => T.commutantProj (Nat.zero_le k)) k,
        η.symm x ∈ basicIdeal (A := T'.evenRow) (fun k => T'.commutantProj (Nat.zero_le k)) k := by
    intro k
    match k with
    | 0 | 1 =>
      obtain ⟨θ, -, -, -, hθ⟩ := T'.exists_equiv T _
      obtain ⟨η, -⟩ := T'.exists_evenRow_equiv T θ hθ
      exact ⟨η, fun x hx => by simp [(Submodule.mem_bot ℂ).1 hx, basicIdeal]⟩
    | n + 2 =>
      obtain ⟨θ, he, hθ⟩ := T'.exists_equiv_proj T n
      obtain ⟨η, hη⟩ := T'.exists_evenRow_equiv T θ hθ
      refine ⟨η, fun x hx => T.map_mem_basicIdeal T' η.symm ?_ hx⟩
      refine EquivLike.injective η ((η.apply_symm_apply _).trans (Subtype.ext ?_))
      exact ((hη _).trans he).symm
  choose η hη using hη
  let F : ∀ k, NewProjection (A := T'.evenRow) (fun k => T'.commutantProj (Nat.zero_le k)) k →
      NewProjection (A := T.evenRow) (fun k => T.commutantProj (Nat.zero_le k)) k :=
    fun k p => ⟨η k p.1, p.2.1.map_equiv (η k), fun h => p.2.2 (by
      simpa using hη k _ h)⟩
  refine Finite.of_injective (β := Σ k, Quotient (equivalenceSetoid (A := T.evenRow)
      (fun k => T.commutantProj (Nat.zero_le k)) k))
    (fun x => ⟨x.1, Quotient.map (F x.1) (fun p q h => by
      obtain ⟨v, hv, hv'⟩ := h
      exact ⟨η x.1 v, by rw [← map_star, ← map_mul, hv],
        by rw [← map_star, ← map_mul, hv']⟩) x.2⟩) ?_
  rintro ⟨k, p⟩ ⟨l, q⟩ hpq
  obtain ⟨rfl, hpq⟩ := Sigma.mk.inj_iff.1 hpq
  have hpq := eq_of_heq hpq
  induction p using Quotient.ind with
  | _ p =>
    induction q using Quotient.ind with
    | _ q =>
      obtain ⟨v, hv, hv'⟩ := Quotient.exact hpq
      refine congrArg (Sigma.mk k) (Quotient.sound ⟨(η k).symm v, ?_, ?_⟩)
      · exact EquivLike.injective (η k) (by simpa [F, map_star] using hv)
      · exact EquivLike.injective (η k) (by simpa [F, map_star] using hv')

end JonesTower

end Canon.Subfactor
