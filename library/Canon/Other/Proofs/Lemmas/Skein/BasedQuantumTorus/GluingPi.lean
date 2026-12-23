import Canon.Other.Proofs.Skein.QuantumTrace.GluingEmbedding
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The gluing map into a finite family of pieces

When the twists of the pieces add up to the twist of the glued surface, pulling exponents back to
the pieces respects products; when every edge has an edge of a piece over it, it is injective.
An element of the tensor product of the pieces in the image of a subalgebra then has exactly one
inverse image, its coefficient at an exponent being that at the exponents pulled back.
-/

noncomputable section

open scoped TensorProduct
open Matrix MulOpposite

namespace Canon.BasedQuantumTorus

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] {κ : n → Type*}
  [∀ k, Fintype (κ k)] {u u' : Rˣ} {L : Matrix ι ι ℤ} {L' : ∀ k, Matrix (κ k) (κ k) ℤ}
  {π : ∀ k, κ k → ι}

omit [Fintype ι] [Fintype n] [∀ k, Fintype (κ k)] in
/-- Exponents are determined by their pullbacks when every edge has one over it. -/
theorem injective_comp_pi (hπ : ∀ i, ∃ k e, π k e = i) :
    Function.Injective fun (a : ι → ℤ) k => a ∘ π k := fun a b hab => by
  funext i
  obtain ⟨k, e, rfl⟩ := hπ i
  exact congr_fun (congr_fun hab k) e

/-- The gluing map keeps the unit. -/
theorem gluingMapPi_one : gluingMapPi u L u' L' π 1 = 1 := by
  rw [← monomial_zero u L, gluingMapPi_monomial]
  exact congrArg (PiTensorProduct.tprod R) (funext fun k => monomial_zero u' (L' k))

/-- The gluing map respects products when the twists of the pieces multiply to that of the glued
surface. -/
theorem gluingMapPi_mul
    (h : ∀ a b : ι → ℤ, ∏ k, u' ^ ((a ∘ π k) ⬝ᵥ L' k *ᵥ (b ∘ π k)) = u ^ (a ⬝ᵥ L *ᵥ b))
    (x y : BasedQuantumTorus u L) :
    gluingMapPi u L u' L' π (x * y) = gluingMapPi u L u' L' π x * gluingMapPi u L u' L' π y := by
  refine (LinearMap.map_mul_iff _).2 ?_ x y
  refine (basis u L).ext fun a => (basis u L).ext fun b => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.mul_apply', basis_apply, monomial_mul_monomial, map_smul, gluingMapPi_monomial,
    PiTensorProduct.tprod_mul_tprod, ← h, Units.coe_prod]
  rw [← MultilinearMap.map_smul_univ]
  refine congrArg _ (funext fun k => ?_)
  rw [Pi.mul_apply, monomial_mul_monomial]
  rfl

/-- The gluing map is injective when every edge has an edge over it. -/
theorem injective_gluingMapPi (hπ : ∀ i, ∃ k e, π k e = i) :
    Function.Injective (gluingMapPi u L u' L' π) := by
  have h : LinearIndependent R fun a : ι → ℤ =>
      PiTensorProduct.tprod R fun k => monomial u' (L' k) (a ∘ π k) := by
    simpa [Function.comp_def, Basis.piTensorProduct_apply] using
      (Basis.piTensorProduct fun k => basis u' (L' k)).linearIndependent.comp _
        (injective_comp_pi hπ)
  intro x y hxy
  refine (basis u L).repr.injective (h ?_)
  simpa [gluingMapPi, Module.Basis.constr_apply, Finsupp.linearCombination_apply] using hxy

omit [Fintype ι] [Fintype n] [∀ k, Fintype (κ k)] in
/-- Exponents on the pieces that agree on edges over the same edge are pulled back from one
vector of exponents. -/
theorem exists_comp_eq {b : ∀ k, κ k → ℤ}
    (hb : ∀ k k' e e', π k e = π k' e' → b k e = b k' e') : ∃ a : ι → ℤ, ∀ k, a ∘ π k = b k := by
  refine ⟨Function.extend (fun p : Σ k, κ k => π p.1 p.2) (fun p => b p.1 p.2) 0, fun k => ?_⟩
  funext e
  have hf : Function.FactorsThrough (fun p : Σ k, κ k => b p.1 p.2) fun p => π p.1 p.2 :=
    fun p q h => hb p.1 q.1 p.2 q.2 h
  exact hf.extend_apply 0 ⟨k, e⟩

/-- A tensor product of multiples of monomials whose exponents agree on edges over the same edge
is in the image of a submodule that contains the monomial glued from them. -/
theorem tprod_mem_map_gluingMapPi {B : Submodule R (BasedQuantumTorus u L)} {b : ∀ k, κ k → ℤ}
    (hb : ∀ k k' e e', π k e = π k' e' → b k e = b k' e')
    (hB : ∀ a : ι → ℤ, (∀ k, a ∘ π k = b k) → monomial u L a ∈ B)
    {x : ∀ k, BasedQuantumTorus u' (L' k)}
    (hx : ∀ k, x k ∈ Submodule.span R {monomial u' (L' k) (b k)}) :
    PiTensorProduct.tprod R x ∈ B.map (gluingMapPi u L u' L' π) := by
  obtain ⟨a, ha⟩ := exists_comp_eq hb
  choose c hc using fun k => Submodule.mem_span_singleton.1 (hx k)
  refine Submodule.mem_map.2 ⟨(∏ k, c k) • monomial u L a, B.smul_mem _ (hB a ha), ?_⟩
  rw [map_smul, gluingMapPi_monomial, ← MultilinearMap.map_smul_univ]
  exact congrArg _ (funext fun k => by rw [ha k, hc k])

/-- A linear map that reverses products and takes values in the image of a subalgebra comes from
exactly one algebra map to the opposite of the subalgebra. -/
theorem existsUnique_algHom_op_gluingMapPi
    (h : ∀ a b : ι → ℤ, ∏ k, u' ^ ((a ∘ π k) ⬝ᵥ L' k *ᵥ (b ∘ π k)) = u ^ (a ⬝ᵥ L *ᵥ b))
    (hπ : ∀ i, ∃ k e, π k e = i) (B : Subalgebra R (BasedQuantumTorus u L))
    {A : Type*} [Semiring A] [Algebra R A]
    (f : A →ₗ[R] ⨂[R] k, BasedQuantumTorus u' (L' k)) (h₁ : f 1 = 1)
    (hm : ∀ x y, f (x * y) = f y * f x)
    (hf : ∀ x, f x ∈ B.toSubmodule.map (gluingMapPi u L u' L' π)) :
    ∃! g : A →ₐ[R] Bᵐᵒᵖ, ∀ x, gluingMapPi u L u' L' π (unop (g x) : B) = f x := by
  choose v hvB hv using fun x => Submodule.mem_map.1 (hf x)
  have inj := injective_gluingMapPi (u := u) (L := L) (u' := u') (L' := L') hπ
  let w : A →ₗ[R] Bᵐᵒᵖ :=
    { toFun := fun x => op ⟨v x, hvB x⟩
      map_add' := fun x y => congrArg op <| Subtype.ext <| inj <| by simp [hv]
      map_smul' := fun r x => congrArg op <| Subtype.ext <| inj <| by simp [hv] }
  refine ⟨AlgHom.ofLinearMap w (congrArg op <| Subtype.ext <| inj <| ?_)
    (fun x y => congrArg op <| Subtype.ext <| inj <| ?_), fun x => hv x, fun g hg => ?_⟩
  · simp [hv, h₁, gluingMapPi_one]
  · simp [hv, hm, gluingMapPi_mul h, w]
  · exact AlgHom.ext fun x => unop_injective <| Subtype.ext <| inj <| (hg x).trans (hv x).symm

/-- The coefficients of a glued element are its coefficients, at the exponents pulled back. -/
theorem repr_gluingMapPi (x : BasedQuantumTorus u L) :
    (Basis.piTensorProduct fun k => basis u' (L' k)).repr (gluingMapPi u L u' L' π x) =
      Finsupp.mapDomain (fun (a : ι → ℤ) k => a ∘ π k) ((basis u L).repr x) := by
  set C := Basis.piTensorProduct fun k => basis u' (L' k) with hC
  have h : C.repr.toLinearMap ∘ₗ gluingMapPi u L u' L' π =
      Finsupp.lmapDomain R R (fun (a : ι → ℤ) k => a ∘ π k) ∘ₗ (basis u L).repr.toLinearMap :=
    (basis u L).ext fun b => by
      have e : PiTensorProduct.tprod R (fun k => monomial u' (L' k) (b ∘ π k)) =
          C fun k => b ∘ π k := by simp [hC, Basis.piTensorProduct_apply]
      simp [e]
  simpa using LinearMap.congr_fun h x

/-- The coefficient of the inverse image at an exponent is the coefficient at its pullbacks. -/
theorem repr_eq_repr_gluingMapPi (hπ : ∀ i, ∃ k e, π k e = i) (x : BasedQuantumTorus u L)
    (a : ι → ℤ) :
    (basis u L).repr x a =
      (Basis.piTensorProduct fun k => basis u' (L' k)).repr (gluingMapPi u L u' L' π x)
        fun k => a ∘ π k := by
  rw [repr_gluingMapPi, Finsupp.mapDomain_apply (injective_comp_pi hπ)]

end Canon.BasedQuantumTorus
