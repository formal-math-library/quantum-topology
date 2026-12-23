import Canon.Lemmas.Links2.LittleCubes.Symmetry
import Canon.Published2.LittleCubes.Symmetry

namespace Published2.LittleCubesSymmetrySanity

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat Published2.LittleCubes

variable {k : ℕ} (ε ε' : Fin k → ℤˣ) (σ σ' : Equiv.Perm (Fin k))

/-- The conjugate of an embedding, after the signed permutation, is the signed permutation after
the embedding. -/
theorem toFun_conj (c : RectEmb k) (t : Fin k → ℝ) :
    (conj ε σ c).toFun (fun i => ((ε i : ℤ) : ℝ) * t (σ i)) =
      fun i => ((ε i : ℤ) : ℝ) * c.toFun t (σ i) := by
  funext i
  simp only [RectEmb.toFun, RectEmb.scale, RectEmb.shift, conj]
  ring

/-- The reflection of the interval exchanges its left half and its right half. -/
theorem conj_half (c : RectEmb 1) (hs : c.scale = fun _ => 1 / 2) (hb : c.shift = fun _ => -1 / 2) :
    (conj (-1) 1 c).scale = (fun _ => 1 / 2) ∧ (conj (-1) 1 c).shift = fun _ => 1 / 2 := by
  refine ⟨funext fun i => congrFun hs _, funext fun i => ?_⟩
  change (((-1 : ℤˣ) : ℤ) : ℝ) * c.shift _ = 1 / 2
  rw [hb]
  norm_num

/-- The functor keeps the map of pointed sets of a morphism and conjugates its embeddings. -/
theorem underlying_conjFunctor {m n : CubeFam k} (f : m ⟶ n) :
    ((CoherentNerve.underlying (conjFunctor ε σ)).map f).1 =
      fun i => (f.1 i).map id fun s => ⟨s.1, conj ε σ s.2⟩ :=
  underlying_conjFunctor_map ε σ f

/-- The map of operads sends the edge of a morphism to the edge of its conjugate. -/
theorem conjOperad_edge {m n : CubeFam k} (f : m ⟶ n) :
    (conjOperad ε σ).app _ (LittleCubesOperad.edge f) =
      LittleCubesOperad.edge ((CoherentNerve.underlying (conjFunctor ε σ)).map f) :=
  conjOperad_app_edge ε σ f

/-- The maps of operads are maps over the nerve of pointed finite sets and compose as the signed
permutations do. -/
theorem conjOperad_action :
    conjOperad ε σ ≫ LittleCubesOperad.proj k = LittleCubesOperad.proj k ∧
      conjOperad 1 1 = 𝟙 (LittleCubesOperad k) ∧
      conjOperad ε σ ≫ conjOperad ε' σ' = conjOperad (fun i => ε' i * ε (σ' i)) (σ * σ') :=
  ⟨conjOperad_proj ε σ, conjOperad_one, conjOperad_conjOperad ε ε' σ σ'⟩

end Published2.LittleCubesSymmetrySanity
