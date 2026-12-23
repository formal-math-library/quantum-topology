import Canon.Algebra.Vertex.Conformal.ModularFunctor
import Canon.Algebra.Vertex.Conformal.ModularFunctor.Sanity

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.Conformal.ModularFunctor

open CFT CFT.ModularFunctorSanity

/-- **Inhabitant.** The tadpole, the φ³-diagram of type `(1, 1)`. -/
example : Phi3Diagram 1 1 := tadpole

/-- **Inhabitant.** The Ising label `σ` on the tadpole's propagator, `ψ` on its leg. -/
example : tadpole.Labelling isingFusion id fun _ => 1 := isingLabelling_tadpole

/-- **Inhabitant.** The Verlinde loop operators of the `SU(2)` level-one theory. -/
example : VerlindeLoopOperators (Fin 2) 0 id := su2LoopOperators

end QT.Witnesses.Algebra.Vertex.Conformal.ModularFunctor
