import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Symmetry

universe w v u

open CategoryTheory Bicategory Bicategory.Opposite

namespace KhovanovLauda.Generators

variable {B : Type u} [Bicategory.{w, v} B] {G : Generators B}

/-- `τ̃` on realisations (rotation by `180°`, taking right adjoints): the realisation in `U^coop`
(`Co Bᵒᵖ`) with the weights of `G` and the right adjoint letters, `E1_n ↦ 1_nF1_{n+2}` and
`F1_{n+2} ↦ 1_{n+2}E1_n`. Each generating 2-morphism goes to its right mate `ζ*`. Dots go to
mates under `E ⊣ F` (resp. `F ⊣ E`), crossings to mates under the composite adjunctions
`EE ⊣ FF` (resp. `FF ⊣ EE`), and cups and caps to mates against `1_n ⊣ 1_n` under
`EF ⊣ EF` (resp. `FE ⊣ FE`).
See more: Khovanov–Lauda, A diagrammatic approach to categorification of quantum groups III,
  §3.3.2, equation (3.46).
Catalogue: qt-con-the-2-functor-tau-tilde-u-to-u-coop-via-right-adjoints-calcu. -/
noncomputable def tauTilde (h : G.Biadjoint) : Generators (Co Bᵒᵖ) where
  obj n := ⟨Opposite.op (G.obj n)⟩
  E n := .op (G.F n).op
  F n := .op (G.E n).op
  dot n := (op2 (conjugateEquiv (adjEF h n) (adjEF h n) (G.dot n))).op
  dotF n := (op2 (conjugateEquiv (adjFE h n) (adjFE h n) (G.dotF n))).op
  cross n := (op2 (conjugateEquiv ((adjEF h n).comp (adjEF h (n + 2)))
    ((adjEF h n).comp (adjEF h (n + 2))) (G.cross n))).op
  crossF n := (op2 (conjugateEquiv ((adjFE h (n + 2)).comp (adjFE h n))
    ((adjFE h (n + 2)).comp (adjFE h n)) (G.crossF n))).op
  cupEF n := (op2 (conjugateEquiv ((adjEF h n).comp (adjFE h n)) (Adjunction.id _)
    (G.cupEF n))).op
  capFE n := (op2 (conjugateEquiv (Adjunction.id _) ((adjFE h n).comp (adjEF h n))
    (G.capFE n))).op
  cupFE n := (op2 (conjugateEquiv ((adjFE h n).comp (adjEF h n)) (Adjunction.id _)
    (G.cupFE n))).op
  capEF n := (op2 (conjugateEquiv (Adjunction.id _) ((adjEF h n).comp (adjFE h n))
    (G.capEF n))).op

/-- `τ̃⁻¹` on realisations (taking left adjoints): the realisation in `U^coop` (`Co Bᵒᵖ`) with the
weights of `G` and the left adjoint letters, `E1_n ↦ 1_nF1_{n+2}` and `F1_{n+2} ↦ 1_{n+2}E1_n`.
Each generating 2-morphism goes to its left mate `*ζ`. Dots go to left mates under `F ⊣ E`
(resp. `E ⊣ F`), crossings to left mates under `FF ⊣ EE` (resp. `EE ⊣ FF`), and cups and caps to
left mates against `1_n ⊣ 1_n` under `EF ⊣ EF` (resp. `FE ⊣ FE`).
See more: Khovanov–Lauda, A diagrammatic approach to categorification of quantum groups III,
  §3.3.2, equation (3.47).
Catalogue: qt-con-the-inverse-2-functor-tau-tilde-1-u-to-u-coop-via-left-adjoi. -/
noncomputable def tauTildeInv (h : G.Biadjoint) : Generators (Co Bᵒᵖ) where
  obj n := ⟨Opposite.op (G.obj n)⟩
  E n := .op (G.F n).op
  F n := .op (G.E n).op
  dot n := (op2 ((conjugateEquiv (adjFE h n) (adjFE h n)).symm (G.dot n))).op
  dotF n := (op2 ((conjugateEquiv (adjEF h n) (adjEF h n)).symm (G.dotF n))).op
  cross n := (op2 ((conjugateEquiv ((adjFE h (n + 2)).comp (adjFE h n))
    ((adjFE h (n + 2)).comp (adjFE h n))).symm (G.cross n))).op
  crossF n := (op2 ((conjugateEquiv ((adjEF h n).comp (adjEF h (n + 2)))
    ((adjEF h n).comp (adjEF h (n + 2)))).symm (G.crossF n))).op
  cupEF n := (op2 ((conjugateEquiv (Adjunction.id _) ((adjEF h n).comp (adjFE h n))).symm
    (G.cupEF n))).op
  capFE n := (op2 ((conjugateEquiv ((adjFE h n).comp (adjEF h n)) (Adjunction.id _)).symm
    (G.capFE n))).op
  cupFE n := (op2 ((conjugateEquiv (Adjunction.id _) ((adjFE h n).comp (adjEF h n))).symm
    (G.cupFE n))).op
  capEF n := (op2 ((conjugateEquiv ((adjEF h n).comp (adjFE h n)) (Adjunction.id _)).symm
    (G.capEF n))).op

end KhovanovLauda.Generators
