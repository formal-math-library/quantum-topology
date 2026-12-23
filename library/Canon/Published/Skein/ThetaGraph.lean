import Canon.Skein.Graph.Basic

/-!
# The theta graph

The theta graph is the simplest graph with vertices among the graphs all of whose vertices are
`n`-valent sources and sinks: it has one source, one sink and `n` parallel edges from the source to
the sink. For `n = 3` it is the theta graph in the narrow sense, with two trivalent vertices and three
edges.

## Main definitions

* `Published.Skein.thetaGraph n`: the theta graph with `n` edges.
-/

namespace Published.Skein

open _root_.Skein

/-- The *theta graph* with `n` edges: it has two vertices, an `n`-valent source `false` and an
`n`-valent sink `true`, which are joined by `n` parallel edges `0, …, n - 1`, directed from the source
to the sink, and no loop. At both vertices the edge `i` has the number `i + 1`.

See more: standard textbooks
Convention: the edges have the same numbers `1, …, n` at the source and at the sink; the graph is abstract, a graph in the sense of Sikora, and comes with no embedding in a plane or a space. -/
def thetaGraph (n : ℕ) : SikoraGraph where
  V := Bool
  E := Fin n
  L := Empty
  src _ := false
  tgt _ := true
  incidenceIndex h := h.1 + 1
  incidenceIndex_bijOn v := by
    have hv : {h : Fin n × Bool | (bif h.2 then true else false) = v} =
        Set.range fun i : Fin n => (i, v) := by
      ext ⟨i, b⟩
      cases b <;> simp [eq_comm]
    have hinj : Function.Injective fun i : Fin n => (i, v) := fun _ _ h => (Prod.ext_iff.1 h).1
    rw [hv, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, -, rfl⟩
      exact ⟨Nat.le_add_left 1 i, i.2⟩
    · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
      exact congrArg (·, v) (Fin.ext (Nat.succ_injective h))
    · rintro k ⟨hk, hkn⟩
      exact ⟨(⟨k - 1, by omega⟩, v), ⟨_, trivial, rfl⟩, Nat.sub_add_cancel hk⟩

end Published.Skein
