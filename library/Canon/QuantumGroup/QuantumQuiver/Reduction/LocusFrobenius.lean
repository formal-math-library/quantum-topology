/-
Quantum Frobenius on the functions of the open locus of the framed representations of a quiver.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.BasisDerivation
import Canon.Lemmas.Supplements.QuantumQuiver.LocusAction
import Canon.Lemmas.Supplements.QuantumQuiver.LocusValues

/-!
# Quantum Frobenius on `O(M_fr(Q, d)°)`

At a primitive root of unity `q` of odd order `ℓ > 1` the functions on `M_fr(Q, d)°` embed in the
centre of `D_q(Mat(Q, d))°`, equivariantly for the quantum group of `GL_d` and so that the classical
moment map goes to the quantum one.  The values are `ℓ`-th powers of the generators.

## Main definition

* `Supplements.locusFrobenius Q d hℓ hℓ1 hq`: the embedding.
-/

noncomputable section

universe u v

namespace Supplements

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ}

/-- The **values of quantum Frobenius**.  Let `X`, `Y` be the matrices of coordinate functions of
an arrow `e` and of its reverse, and `A`, `D` those of the generators of `D_q(Mat(Q, d))°`.  Between
different vertices `φ` takes `X` to `(q - q⁻¹)^ℓ` times the `ℓ`-th powers of the entries of `A`, and
`-Y (1 + X Y)⁻¹` to those of `D`.  At a loop `A` and `D` are the images of the generating matrix
under two homomorphisms `a`, `b` from `O_q(GL_N)`; there `φ` takes `1 + X Y` to the image under `a`
of the coordinate matrix of `O(GL_N) ⊆ O_q(GL_N)`, and `X` to the inverse of that under `b`. -/
def IsLocusFrobenius (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d) : Prop :=
  ∀ e,
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    let A : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ :=
      DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)
    let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ :=
      DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)
    (Q.s e ≠ Q.t e →
      X.map φ = ((q : ℂ) - ↑q⁻¹) ^ ℓ • A.map (· ^ ℓ) ∧
        (Y * -(1 + X * Y)⁻¹).map φ = D.map (· ^ ℓ)) ∧
    ∀ h : Q.s e = Q.t e,
      ∃ a b : ReflectionAlgebra q (d (Q.s e)) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
        (reflGen q _).map a = A.submatrix id (Fin.cast (congrArg d h)) ∧
        (reflGen q _).map b = D.submatrix (Fin.cast (congrArg d h)) id ∧
        (1 + X * Y).map φ = (glGen _).map (a.comp (reflectionFrobenius hℓ hℓ1 hq _)) ∧
        (X.submatrix id (Fin.cast (congrArg d h))).map φ *
          (glGen _).map (b.comp (reflectionFrobenius hℓ hℓ1 hq _)) = 1

/-- The values determine the homomorphism. -/
theorem IsLocusFrobenius.eq {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}
    {φ ψ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    (hφ : IsLocusFrobenius hℓ hℓ1 hq φ) (hψ : IsLocusFrobenius hℓ hℓ1 hq ψ) : φ = ψ := by
  have key : ∀ e, (FramedLocusRing.gen ℂ Q d (.inl e)).map φ =
        (FramedLocusRing.gen ℂ Q d (.inl e)).map ψ ∧
      (FramedLocusRing.gen ℂ Q d (.inr e)).map φ =
        (FramedLocusRing.gen ℂ Q d (.inr e)).map ψ := fun e => by
    by_cases h : Q.s e = Q.t e
    · obtain ⟨a, b, ha, hb, h₁, h₂⟩ := (hφ e).2 h
      obtain ⟨a', b', ha', hb', h₁', h₂'⟩ := (hψ e).2 h
      obtain rfl : a = a' := reflectionAlgHom_ext fun i j =>
        congrFun (congrFun (ha.trans ha'.symm) i) j
      obtain rfl : b = b' := reflectionAlgHom_ext fun i j =>
        congrFun (congrFun (hb.trans hb'.symm) i) j
      exact map_eq_of_loop (φ := φ.toRingHom) (ψ := ψ.toRingHom) h
        ((isUnit_glGen _).map (AlgHom.mapMatrix _)) h₂ h₂' (h₁.trans h₁'.symm)
    · have hX := ((hφ e).1 h).1.trans ((hψ e).1 h).1.symm
      exact ⟨hX, map_eq_of_twist (φ := φ.toRingHom) (ψ := ψ.toRingHom)
        (ShortProofs.QuiverReduction.isUnit_det_locusFactor e).1 hX
          (((hφ e).1 h).2.trans ((hψ e).1 h).2.symm)⟩
  refine locusHom_ext ?_
  rintro (e | e)
  exacts [(key e).1, (key e).2]

/-- The chart of `O(M_fr(Q, d)°)` followed by the Frobenius embedding of its target has the values
of quantum Frobenius. -/
theorem isLocusFrobenius_comp (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    IsLocusFrobenius hℓ hℓ1 hq
      ((frobeniusEmbedding Q d hℓ hℓ1 hq).comp (ShortProofs.QuiverReduction.momentChart Q d)) :=
  fun _ => ⟨frobeniusComp_arrow hℓ hℓ1 hq, exists_frobeniusComp_loop hℓ hℓ1 hq⟩

/-- **Quantum Frobenius exists**: one homomorphism has its values, and only one.  It is a central
embedding, and on `O(GL_d) ⊆ O_q(GL_d)` the quantum moment map is the classical one followed by
it. -/
theorem exists_locusFrobenius (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      IsLocusFrobenius hℓ hℓ1 hq φ ∧ (∀ ψ, IsLocusFrobenius hℓ hℓ1 hq ψ → ψ = φ) ∧
        (∀ z a, φ z * a = a * φ z) ∧ Function.Injective φ ∧
        ∀ v, ∃ μ : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
          (reflGen q (d v)).map μ = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v ∧
            (glGen (d v)).map (μ.comp (reflectionFrobenius hℓ hℓ1 hq (d v))) =
              (FramedLocusRing.momentMap ℂ Q d v).map φ :=
  ⟨_, isLocusFrobenius_comp hℓ hℓ1 hq, fun _ hψ => hψ.eq (isLocusFrobenius_comp hℓ hℓ1 hq),
    frobeniusComp_comm hℓ hℓ1 hq, frobeniusComp_injective hℓ hℓ1 hq,
    exists_frobeniusComp_momentMap hℓ hℓ1 hq⟩

variable (Q d) in
/-- **Quantum Frobenius** `O(M_fr(Q, d)°) ↪ D_q(Mat(Q, d))°` at a primitive root of unity `q` of odd
order `ℓ > 1`: the central embedding, equivariant for Lusztig's quantum group of `GL_d`, that takes
the classical moment map to the quantum one and the coordinate functions to `ℓ`-th powers.  For an
arrow between different vertices `X` goes to `(q - q⁻¹)^ℓ x^ℓ` and `-Y (1 + X Y)⁻¹` to `∂^ℓ`; for a
loop, where `D_q(Mat(Q, d))°` is generated by two copies `A`, `D` of `O_q(GL_N)`, quantum Frobenius
on `O(GL_N)` gives the images of `1 + X Y` and of the inverse of `X`.  It is the only homomorphism
with these values (`exists_locusFrobenius`).  No central embedding with a commutative square of
moment maps takes `X` and `Y` to multiples of `x^ℓ` and `∂^ℓ` (`eq_of_intertwines`, for one arrow).

See more: ganev-jordan-safronov p.58
See more: ganev-jordan-safronov p.51
Convention: the embedding alone, not the Poisson order it gives; `ℓ`-th powers in coordinates for which the square commutes: (5.1) and Definition 5.15 invert opposite factors, so `-Y (1 + X Y)⁻¹` replaces `Y` and `x` gets `(q - q⁻¹)^ℓ`; at a loop `D_q` quantises `GL_N × GL_N`, with `A = 1 + X Y`, `D = X⁻¹`. -/
def locusFrobenius (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d :=
  (exists_locusFrobenius hℓ hℓ1 hq).choose

/-- The values of quantum Frobenius. -/
theorem isLocusFrobenius_locusFrobenius (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    IsLocusFrobenius hℓ hℓ1 hq (locusFrobenius Q d hℓ hℓ1 hq) :=
  (exists_locusFrobenius hℓ hℓ1 hq).choose_spec.1

/-- **Quantum Frobenius is equivariant**: Lusztig's quantum groups of the `𝔤𝔩_(d v)` act on its
values through their own quantum Frobenius, `K_μ` as one, and `E_p^(n)`, `F_p^(n)` as the divided
powers `e_p^(n/ℓ)`, `f_p^(n/ℓ)` if `ℓ` divides `n` and as zero otherwise.  Here `e_p` and `f_p` are
the derivations by which matrix units change the basis. -/
theorem locusFrobenius_act (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (v : Q.I₀) :
    let φ := locusFrobenius Q d hℓ hℓ1 hq
    let ρ := ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act
    (∀ μ z, ρ (RestrictedUq.K _ ℂ q μ) (φ z) = φ z) ∧ ∀ p : Fin (d v - 1),
      ∃ e f : Derivation ℂ (FramedLocusRing ℂ Q d) (FramedLocusRing ℂ Q d),
        (∀ x,
          let X := FramedLocusRing.gen ℂ Q d x
          X.map e = commStep (vertexStep d v (p + 1) p _) (vertexStep d v (p + 1) p _) X ∧
            X.map f = commStep (vertexStep d v p (p + 1) _) (vertexStep d v p (p + 1) _) X) ∧
        ∀ n z, ρ (RestrictedUq.E _ ℂ q p n) (φ z) = frobeniusPower ℓ φ e n z ∧
          ρ (RestrictedUq.F _ ℂ q p n) (φ z) = frobeniusPower ℓ φ f n z := by
  rw [(isLocusFrobenius_locusFrobenius (Q := Q) (d := d) hℓ hℓ1 hq).eq
    (isLocusFrobenius_comp hℓ hℓ1 hq)]
  exact ⟨frobeniusComp_act_K hℓ hℓ1 hq v, fun p =>
    exists_derivation_of_isNaturalAction isNaturalAction_locusAction
      (frobeniusComp_act_E hℓ hℓ1 hq v p) (frobeniusComp_act_F hℓ hℓ1 hq v p)⟩

end Supplements

end
