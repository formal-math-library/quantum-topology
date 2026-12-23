import Canon.WFoam.Expansion
import Canon.WFoam.VertexAut
import Canon.KashiwaraVergne.Solution

/-!
# Expansions of w-tangled foams and Kashiwara–Vergne solutions

The theorems of Bar-Natan and Dancso that the group-like, v-small homomorphic expansions of
the w-tangled foams with trivial value of the wen, respectively of the orientable w-tangled
foams, correspond to the solutions of the generalized Kashiwara–Vergne problem, with even
Duflo function in the first case.
-/

namespace WFoamB

/-- **Expansions of w-tangled foams and even Kashiwara–Vergne solutions** (Bar-Natan–Dancso,
Theorem 4.8), over the rational numbers.

1. There is a homomorphic expansion `Z : wTF → 𝒜ˢʷ` whose values on the generators are group-like.
2. The homomorphic expansions that are group-like and v-small and whose value on the wen is the
   empty diagram are in bijection with the solutions `(F, a)`, `F = exp u`, of the generalized
   Kashiwara–Vergne problem whose Duflo function `a` has no constant term and is even. The
   bijection sends `Z` to `(F, a)` as follows: `F = exp (D²¹)` for the value `V = e^b e^{u(D)}`
   of `Z` on the vertex, and the value of the cap is `exp (∑_{k ≥ 2} c_k w_k)` for the wheels
   `w_k` on the capped strand, with coefficients `c_k` determined by `Z` and
   `a(x) = -2 ∑_{k ≥ 2} c_k x^k`.

This is our formal reading of the claim as printed, and Lean contradicts that reading in
`Canon/Lemmas/FurtherProofs/Refutations/EvenFoamExpansions.lean`: we read the sign as a likely misprint. The theorem
with `a(x) = 2 ∑_{k ≥ 2} c_k x^k` is `FurtherProofs.expansions_wTF_equiv_evenSolutions`.

Which text, and whose reading. The statement follows the authors' revised text, the version
attached to their corrigendum of January 2025. Definition 3.21 of the source defines the
divergence through `(l − u)D`, while the last line of the proof of Proposition 3.27 writes
`uD − lD = div D`. With the definition as given the correspondence sends `c` to `a = 2c`, where
the source prints `a := −2c`; the bijection itself is not affected. The corrigendum does not
mention this sign, so the reading with `a = 2c` is the library's own. We read the printed sign as a likely
misprint.

Catalogue: qt-thm-expansions-of-w-tangled-foams-and-even-kashiwara-vergne-solutions
See more: bar-natan-dancso-w-knotted-ii p.40
See more: bar-natan-dancso-w-knotted-ii p.45
-/
theorem expansions_wTF_equiv_even_solutions :
    (∃ Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m,
        IsHomomorphicExpansion ℚ Z ∧
          ∀ g, ArrowSpace.IsGroupLike ℚ false (Z (wTF.gen g).1 (wTF.gen g).2)) ∧
      ∃ e : {Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m //
            IsHomomorphicExpansion ℚ Z ∧ (∀ α x, ArrowSpace.IsGroupLike ℚ false (Z α x)) ∧
              ArrowSpace.IsVSmall ℚ false Z ∧ ArrowSpace.IsWenValue ℚ Z 1} ≃
          {p : KV.tder ℚ 2 × PowerSeries ℚ // KV.IsSolution p.1 ∧
            KV.IsDufloFunction p.1 p.2 ∧ PowerSeries.constantCoeff p.2 = 0 ∧
            PowerSeries.evalNegHom p.2 = p.2},
        ∀ Z, ∃ (V : GradedCompletion (ArrowAlgebra.degreePart ℚ 2)) (c : KV.Ass ℚ (Fin 1)),
          ArrowSpace.IsVertexValue ℚ false Z.1 V ∧ IsVertexTangentialAut V (e Z).1.1 ∧
            ArrowSpace.IsPlacedOnStrands ℚ false true (Function.Embedding.refl (Fin 1))
              (GradedCompletion.exp
                (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c))))
              (ArrowSpace.capValue ℚ false Z.1) ∧
            (∀ c' : KV.Ass ℚ (Fin 1),
              ArrowSpace.IsPlacedOnStrands ℚ false true (Function.Embedding.refl (Fin 1))
                (GradedCompletion.exp
                  (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c'))))
                (ArrowSpace.capValue ℚ false Z.1) →
                ∀ k, 2 ≤ k →
                  GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c' =
                    GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c) ∧
            ∀ k, PowerSeries.coeff k (e Z).1.2 • FreeAlgebra.ι ℚ (0 : Fin 1) ^ k =
              (-2 : ℚ) • GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c :=
  sorry

/-- **Expansions of orientable w-tangled foams and Kashiwara–Vergne solutions**
(Bar-Natan–Dancso, Theorem 4.23), over a field `K` of characteristic zero.

1. There is a homomorphic expansion `Z : wTFᵒ → 𝒜ˢʷ`, for all the operations, all of whose values
   are group-like.
2. The homomorphic expansions that are group-like and v-small are in bijection with the solutions
   `(F, a)`, `F = exp u`, of the generalized Kashiwara–Vergne problem whose Duflo function `a` has
   no terms of degree `0` and `1`. The bijection sends `Z` to `(F, a)` by `F = exp (D²¹)` for the
   value `V = e^b e^{u(D)}` of `Z` on the vertex and by the value `exp (∑_{k ≥ 2} c_k w_k)` of `Z`
   on the cap, `a(x) = -2 ∑_{k ≥ 2} c_k x^k`.

This is the claim as we formalise it, and its negation is proved in
`Canon/Lemmas/FurtherProofs/Refutations/OrientableFoamExpansions.lean`: the expansions that
commute with all the operations have an even Duflo function, and not every solution has one. The
theorem for the operations that the printed proof uses is
`FurtherProofs.expansions_wTFo_equiv_solutions_of_operations`.

The text followed is the authors' revised one, which is attached to their corrigendum of January
2025. There wenjugation acts on all orientable foams, also on those with caps (Definitions 4.20 and
4.21), and disc unzip acts on every capped edge. Each of the two forces an even Duflo function. The authors do not seem to mean this: their proof leaves the odd part of the value on the cap free, and the
corrigendum says that the theorem remains true. So the negation is that of the printed statement and
not of the theorem that they mean. That theorem is true if wenjugation acts only on foams without
caps and disc unzip only at positive vertices, as in the theorem named above. The corrigendum does
not mention this, and the correction is this library's own.

Catalogue: qt-thm-expansions-of-orientable-w-foams-and-kashiwara-vergne-solutions
See more: bar-natan-dancso-w-knotted-ii p.47
See more: bar-natan-dancso-w-knotted-ii p.46
-/
theorem expansions_wTFo_equiv_solutions {K : Type*} [Field K] [CharZero K] :
    (∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionO K Z ∧ ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
      ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
              ArrowSpace.IsVSmall K true Z} ≃
          {p : KV.tder K 2 × PowerSeries K // KV.IsSolution p.1 ∧ KV.IsDufloFunction p.1 p.2 ∧
            PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0},
        ∀ Z, ∃ (V : GradedCompletion (ArrowAlgebra.degreePart K 2)) (c : KV.Ass K (Fin 1)),
          ArrowSpace.IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1.1 ∧
            ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
              (GradedCompletion.exp
                (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c))))
              (ArrowSpace.capValue K true Z.1) ∧
            ∀ k, PowerSeries.coeff k (e Z).1.2 • FreeAlgebra.ι K (0 : Fin 1) ^ k =
              (-2 : K) • GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 1)) k c :=
  sorry

end WFoamB
