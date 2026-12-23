import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Monic
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteOverCenter
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Skein algebras finite over a subalgebra

A skein algebra spanned by chord diagrams on finitely many bands, in which the diagrams that are
connected and free of crossings and turns are unit multiples of simple closed curves, is finite
over every subalgebra that contains a monic, non-constant value at each simple closed curve.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

open ChordCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {o : ManifoldOrientation I F}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- A skein algebra spanned by chord diagrams whose simple ones are simple closed curves is finite
over a subalgebra with monic values at the simple closed curves. -/
theorem moduleFinite_of_rules {β : Type*} [Finite β] {C : Rules β R (SkeinAlgebra o R A)}
    (hspan : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤)
    (hloop : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l →
      IsConnected C.disc l →
        ∃ γ : SimpleClosedCurve I F, UnitMultiple R (C.val l) (γ.skein o R A))
    (Z : Subalgebra R (SkeinAlgebra o R A))
    (hZ : ∀ γ : SimpleClosedCurve I F, ∃ P : Polynomial R,
      P.Monic ∧ 0 < P.natDegree ∧ Polynomial.aeval (γ.skein o R A) P ∈ Z) :
    Module.Finite Z (SkeinAlgebra o R A) :=
  Rules.moduleFinite_subalgebra_of_aeval_mem Z hspan fun l hl hc ht hcon =>
    let ⟨γ, hγ⟩ := hloop l hl hc ht hcon
    ⟨_, hγ, hZ γ⟩

/-- A skein algebra spanned by chord diagrams whose simple ones are simple closed curves is finite
over a subalgebra that contains a threading `T_N`, `N > 0`, of every simple closed curve. -/
theorem moduleFinite_of_rules_of_threaded {β : Type*} [Finite β] [Nontrivial R]
    {C : Rules β R (SkeinAlgebra o R A)}
    (hspan : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤)
    (hloop : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l →
      IsConnected C.disc l →
        ∃ γ : SimpleClosedCurve I F, UnitMultiple R (C.val l) (γ.skein o R A))
    {N : ℕ} (hN : 0 < N) (Z : Subalgebra R (SkeinAlgebra o R A))
    (hZ : ∀ γ : SimpleClosedCurve I F,
      Polynomial.aeval (γ.skein o R A) (Polynomial.Chebyshev.C R N) ∈ Z) :
    Module.Finite Z (SkeinAlgebra o R A) :=
  moduleFinite_of_rules hspan hloop Z fun γ =>
    ⟨_, (monic_natDegree_chebyshevC R hN).1, by rwa [(monic_natDegree_chebyshevC R hN).2], hZ γ⟩

end Canon.SkeinAlgebra

end
