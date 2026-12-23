import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceTensor

/-!
# The torus of a single face

For a triangle gluing with one face whose sides are three different edges, the torus of a single
triangle maps to the Chekhov–Fock algebra, the sides going to their edges. The corner matrices go
to the values of Bonahon and Wong on corner arcs, and even monomials to balanced ones.
-/

noncomputable section

namespace Canon.TriangleGluing

open Matrix BasedQuantumTorus QuantumTrace

variable {R : Type*} [CommRing R] {E F : Type*} (G : TriangleGluing E F) (ω : Rˣ) {f : F}

/-- The exponents on the edges given by exponents on the sides of a face. -/
def sideExponent (f : F) : (Fin 3 → ℤ) →+ (E → ℤ) where
  toFun := fun a e => by classical exact ∑ n, if G.side f n = e then a n else 0
  map_zero' := by ext e; simp
  map_add' a b := by ext e; simp [Finset.sum_add_distrib, ite_add_zero]

/-- On the sides of the face themselves nothing changes. -/
theorem sideExponent_comp_side (hinj : Function.Injective (G.side f)) (a : Fin 3 → ℤ) :
    G.sideExponent f a ∘ G.side f = a := by
  funext n
  simp [sideExponent, hinj.eq_iff]

/-- One exponent on a side is that exponent on its edge. -/
theorem sideExponent_single [DecidableEq E] (n : Fin 3) (x : ℤ) :
    G.sideExponent f (Pi.single n x) = Pi.single (G.side f n) x := by
  funext e
  simp only [sideExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single n (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same,
    Pi.single_apply]
  split_ifs <;> grind

variable [Fintype E]

/-- The map from the torus of a single triangle for a gluing with one face. -/
def faceHom (hf : ∀ f', f' = f) (hinj : Function.Injective (G.side f)) :
    BasedQuantumTorus ω faceMatrix →ₐ[R] G.ChekhovFockAlgebra ω :=
  BasedQuantumTorus.map (G.sideExponent f) fun a b => by
    have : Unique F := ⟨⟨f⟩, hf⟩
    rw [← G.prod_zpow_faceMatrix ω, Fintype.prod_unique, hf default,
      G.sideExponent_comp_side hinj, G.sideExponent_comp_side hinj]

variable (hf : ∀ f', f' = f) (hinj : Function.Injective (G.side f))

/-- A monomial goes to the monomial of the exponents on the edges. -/
theorem faceHom_monomial (a : Fin 3 → ℤ) :
    G.faceHom ω hf hinj (monomial ω faceMatrix a) =
      monomial ω G.skewAdjacency (G.sideExponent f a) :=
  BasedQuantumTorus.map_monomial _ _ a

/-- A corner matrix goes to the value of the arc at that corner. -/
theorem faceHom_cornerMatrix [DecidableEq E] (n : Fin 3) (p q : ℤˣ) :
    G.faceHom ω hf hinj (cornerMatrix ω n p q) =
      if p = -1 ∧ q = 1 then 0
      else monomial ω G.skewAdjacency
        (Pi.single (G.side f (n + 1)) (p : ℤ) + Pi.single (G.side f n) (q : ℤ)) := by
  rw [cornerMatrix]
  split_ifs
  · simp
  · rw [faceHom_monomial, cornerExponent_eq_single_add, map_add, sideExponent_single,
      sideExponent_single]

end Canon.TriangleGluing
