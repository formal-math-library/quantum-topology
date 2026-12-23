import Canon.Topology.ThreeManifold.HomologyCobordism.Basic

namespace QT.Witnesses.Topology.ThreeManifold.HomologyCobordism.Basic

open Set unitInterval

/-- The disc `Σ = [-1,1]²`. -/
abbrev Square : Type := ↥(Icc (-1 : ℝ × ℝ) 1)

/-- The standard half-size chart of `Σ × ℝ`. -/
noncomputable def squareChart : C(SkeinCube, Square × ℝ) :=
  ⟨fun p => (⟨((1 / 2 : ℝ) * p.1.1, (1 / 2 : ℝ) * p.1.2.1), by
    obtain ⟨⟨h1, h2, -⟩, h4, h5, -⟩ := p.2
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at *
    exact ⟨⟨by simp only [Prod.fst_neg, Prod.fst_one]; linarith,
      by simp only [Prod.snd_neg, Prod.snd_one]; linarith⟩,
      ⟨by simp only [Prod.fst_one]; linarith, by simp only [Prod.snd_one]; linarith⟩⟩⟩,
    (1 / 2 : ℝ) * p.1.2.2), by fun_prop⟩

end QT.Witnesses.Topology.ThreeManifold.HomologyCobordism.Basic
