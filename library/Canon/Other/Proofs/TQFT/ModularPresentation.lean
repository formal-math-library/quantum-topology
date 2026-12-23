import Canon.Other.Proofs.TQFT.ModularComputad
import Canon.Other.Proofs.TQFT.ModularObject
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Relations

/-!
# The anomaly-free modular presentation

The presentation `O` of a symmetric monoidal bicategory: one generating object, four generating
1-morphisms, eighteen generating 2-morphisms, and the relations of an anomaly-free modular object,
imposed on the tautological data of the free symmetric monoidal bicategory on these generators.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalComputad

namespace ModularPresentation

open SymmetricMonoidalPresentation in
/-- The tautological modular-object data of the free symmetric monoidal bicategory on the
generators: each field is its generator. -/
def generators : ModularObjectData (Free computad.freePresentation) where
  obj := ⟨circle⟩
  pants := Free.ofHom Gen₁.pants
  copants := Free.ofHom Gen₁.copants
  cup := Free.ofHom Gen₁.cup
  cap := Free.ofHom Gen₁.cap
  alpha := Free.ofHom₂ Gen₂.alpha
  alphaInv := Free.ofHom₂ Gen₂.alphaInv
  rho := Free.ofHom₂ Gen₂.rho
  rhoInv := Free.ofHom₂ Gen₂.rhoInv
  lambda := Free.ofHom₂ Gen₂.lambda
  lambdaInv := Free.ofHom₂ Gen₂.lambdaInv
  beta := Free.ofHom₂ Gen₂.beta
  betaInv := Free.ofHom₂ Gen₂.betaInv
  theta := Free.ofHom₂ Gen₂.theta
  thetaInv := Free.ofHom₂ Gen₂.thetaInv
  eta := Free.ofHom₂ Gen₂.eta
  etaDag := Free.ofHom₂ Gen₂.etaDag
  eps := Free.ofHom₂ Gen₂.eps
  epsDag := Free.ofHom₂ Gen₂.epsDag
  nu := Free.ofHom₂ Gen₂.nu
  nuDag := Free.ofHom₂ Gen₂.nuDag
  mu := Free.ofHom₂ Gen₂.mu
  muDag := Free.ofHom₂ Gen₂.muDag

end ModularPresentation

open ModularPresentation in
/-- The anomaly-free modular presentation `O`: one object, the four generating 1-morphisms, the
eighteen generating 2-morphisms, and as relations those of an anomaly-free modular object, imposed
on the tautological data of the free symmetric monoidal bicategory on the generators. The
symmetric monoidal bicategory it presents is `anomalyFreeModularPresentation.Free`.


-/
def anomalyFreeModularPresentation : SymmetricMonoidalPresentation.{0} :=
  computad.presentation fun p q => generators.AnomalyFreeRelation p q

end Canon
