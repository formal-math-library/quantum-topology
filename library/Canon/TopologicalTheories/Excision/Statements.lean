/-
Excision along tori for twisted singular instanton homology: statement.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism

/-!
# Excision along tori: statement

* `FarTopology.Excision.torusExcision_twisted`: the standard cobordisms induce mutually inverse
  maps of the twisted singular instanton groups.
-/

open CategoryTheory

namespace FarTopology.Excision

/-- **Floer excision along tori for twisted singular instanton homology.**  For an excision along
tori from `(Y, K, ω)` to `(Y', K', ω')` in which the components missing the tori satisfy the
non-integral condition, auxiliary data exist: fields normal to the tori, that of `Y'` cut and
glued from that of `Y`, and regular data on the standard cobordisms `W` and `W̄`.  For all such
data the chain maps of `W` and `W̄` commute with the differentials and the induced maps
`I^ω(Y, K)^φ ⟶ I^ω'(Y', K')^φ'` and back are inverse to each other.

The chain maps also keep the canonical mod 2 grading, even if `Y` and `Y'` differ in their numbers
of components or in their Betti numbers: the degree of a critical point is the parity of the index
of the operator that orients it, and the map of every cobordism with an almost complex structure
keeps it (`Supplements.chainMap_mem_parityPart`).

First proved or stated (we believe): Floer (1990), Instanton homology, surgery, and knots (original excision); Kronheimer, Mrowka (2011), Khovanov homology is an unknot-detector (twisted link version).
See more: kronheimer-mrowka-unknot-detector p.70
Convention: part (A) is stated, all of Theorem 5.6 on the cited page; the versions (B) for higher genus in instanton and monopole homology are left out; fields are straight in the collars, and so is `ω`, which an isotopy achieves; the data of the cobordisms are 1-good, which the maps and their composites use.
Catalogue: qt-thm-w-floer-excision-along-tori-for-instanton-homology -/
theorem torusExcision_twisted {X X' : TwistedLink} (D : TorusExcision X X')
    (h : D.IsNonIntegralAway) :
    (∃ (a : TwistedFloerData X (dualClasses D.tori))
        (a' : TwistedFloerData X' (dualClasses D.symm.tori)),
        D.IsAdapted a ∧ D.symm.IsAdapted a' ∧ D.IsTransported a a' ∧
          (∃ (W : D.StandardCobordism)
              (E : CobordismData a a' W.left W.right W.surface W.curve (dualClasses W.slices)),
            W.IsProductField E.complexField a ∧ E.IsGood 1) ∧
          ∃ (W' : D.symm.StandardCobordism)
              (E' : CobordismData a' a W'.left W'.right W'.surface W'.curve
                (dualClasses W'.slices)),
            W'.IsProductField E'.complexField a' ∧ E'.IsGood 1) ∧
      ∀ (a : TwistedFloerData X (dualClasses D.tori))
        (a' : TwistedFloerData X' (dualClasses D.symm.tori)),
        D.IsAdapted a → D.symm.IsAdapted a' → D.IsTransported a a' →
          ∀ (W : D.StandardCobordism)
            (E : CobordismData a a' W.left W.right W.surface W.curve (dualClasses W.slices))
            (W' : D.symm.StandardCobordism)
            (E' : CobordismData a' a W'.left W'.right W'.surface W'.curve (dualClasses W'.slices)),
            W.IsProductField E.complexField a → E.IsGood 1 →
              W'.IsProductField E'.complexField a' → E'.IsGood 1 →
                CobordismData.IsChainMap E.chainMap ∧ CobordismData.IsChainMap E'.chainMap ∧
                E.inducedMap ≫ E'.inducedMap = 𝟙 a.homology ∧
                E'.inducedMap ≫ E.inducedMap = 𝟙 a'.homology := sorry

end FarTopology.Excision
