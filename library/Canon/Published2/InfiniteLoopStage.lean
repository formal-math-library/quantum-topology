/-
The maps between the loop spaces of a spectrum and the maps from them to its infinite loop space.
-/
import Canon.CobordismProgram.InfiniteLoop

/-!
# The stages of an infinite loop space

The infinite loop space `Ω^∞ E` of a spectrum `E` is the colimit of the spaces `Ω^n E_n`, its
stages, along the maps `Ω^n E_n → Ω^{n+1} E_{n+1}` that the structure maps give.

## Main definitions

* `Published2.InfiniteLoopStage.stageMap E h`: the map `Ω^p E_p → Ω^n E_n` for `h : p ≤ n`.
* `Published2.InfiniteLoopStage.toInfiniteLoop E n`: the map `Ω^n E_n → Ω^∞ E`.
-/

namespace Published2.InfiniteLoopStage

open CategoryTheory Limits CobordismProgram

variable (E : SequentialSpectrum.{0})

/-- The **composite structure map** `Ω^p E_p → Ω^n E_n` of a spectrum `E` for `p ≤ n`: the composite
of the maps `Ω^q E_q → Ω^{q+1} E_{q+1}` for `p ≤ q < n`, each of them `Ω^q` of the adjoint
`E_q → Ω E_{q+1}` of the structure map.

See more: gmtw-homotopy-type-cobordism p.12 -/
noncomputable def stageMap {p n : ℕ} (h : p ≤ n) : loopStage E p ⟶ loopStage E n :=
  (Functor.ofSequence (loopStageSucc E)).map (homOfLE h)

/-- The **canonical map** `Ω^n E_n → Ω^∞ E` of a loop space of a spectrum `E` to its infinite loop
space, the colimit of these loop spaces.

See more: gmtw-homotopy-type-cobordism p.12
Convention: spaces are simplicial sets, the loop space is replaced by its singular set. -/
noncomputable def toInfiniteLoop (n : ℕ) : TopCat.toSSet.obj (loopStage E n) ⟶ infiniteLoop.obj E :=
  colimit.ι (loopSystem E) n

end Published2.InfiniteLoopStage
