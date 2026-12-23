import Canon.Skein.Cluster.FockGoncharov.ModularGroup
import Canon.Skein.Cluster.Ensemble.Surface

noncomputable section

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation) (m : ℕ)

/-- The nodes of the `m`-triangulation of `Δ`, its points other than the vertices of `Δ`: those
inside the faces and on the interior edges, and `m - 1` nodes on each boundary edge. -/
abbrev FockGoncharovNode : Type :=
  Δ.FockGoncharovIndex m ⊕ {e // ¬Δ.IsInteriorEdge e} × Fin (m - 1)

variable [DecidableEq Δ.Face]

instance : DecidableEq (Δ.FockGoncharovNode m) :=
  instDecidableEqSum

/-- Whether the point `p` of the face `f` is the node `x`. The nodes on a boundary edge are numbered
in the direction in which the boundary of the face beside it runs through the edge. -/
def isNodeAt (f : Δ.Face) (p : SubdivisionPoint m) : Δ.FockGoncharovNode m → Bool
  | .inl a => (Δ.pointLabel m f p).any (· == a)
  | .inr (e, t) => decide (∃ k, Δ.side f k = e ∧ p.coord (k + 2) = 0 ∧ p.coord (k + 1) = t + 1)

/-- The number of arrows from the node `x` to the node `y` that run inside the faces. -/
def innerArrowCount (x y : Δ.FockGoncharovNode m) : ℕ :=
  ∑ f : Δ.Face, ∑ p : SubdivisionPoint m, ∑ q : SubdivisionPoint m, ∑ k : Fin 3,
    if p.coord k = q.coord k + 1 ∧ q.coord (k + 1) = p.coord (k + 1) + 1 ∧
      p.coord (k + 2) ≠ 0 ∧ Δ.isNodeAt m f p x ∧ Δ.isNodeAt m f q y then 1 else 0

/-- The arrows from a node on a boundary edge to the next one count one half. -/
def boundaryArrow : Δ.FockGoncharovNode m → Δ.FockGoncharovNode m → ℚ
  | .inr (e, s), .inr (e', t) => if e = e' ∧ (t : ℕ) = s + 1 then 1 / 2 else 0
  | _, _ => 0

/-- The seed of the pair of moduli spaces `(X_{PGL_m, S}, A_{SL_m, S})` at an ideal triangulation
`Δ` of the surface `S`. It has one basis vector for each node of the `m`-triangulation of `Δ`, and
the nodes on the boundary edges are frozen. Each small triangle of the `m`-triangulation of a face
that points the same way as the face has its three sides as arrows, with the orientation of `S`.
An arrow from `x` to `y` adds `1` to `(e_x, e_y)`, or `1 / 2` if it lies on the boundary of `S`;
along an interior edge the arrows of the two faces cancel. All multipliers are `1`. -/
def fockGoncharovSeed : ClusterEnsemble.LatticeSeed (Δ.FockGoncharovNode m)
    (Δ.FockGoncharovNode m → ℤ) :=
  ClusterEnsemble.Seed.toLatticeSeed
    { frozen := Set.range Sum.inr
      ε := Matrix.of fun x y => Δ.innerArrowCount m x y + Δ.boundaryArrow m x y -
        (Δ.innerArrowCount m y x + Δ.boundaryArrow m y x)
      ε_int x y h := by
        refine ⟨Δ.innerArrowCount m x y - Δ.innerArrowCount m y x, ?_⟩
        have h₀ : Δ.boundaryArrow m x y = 0 ∧ Δ.boundaryArrow m y x = 0 := by
          rcases x with x | x <;> rcases y with y | y
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ h
        simp [h₀.1, h₀.2]
      d _ := 1
      d_pos _ := one_pos
      gcd_d := fun ⟨a⟩ => Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self
        Finset.normalize_gcd) (Finset.gcd_dvd (Finset.mem_univ a))
      skew x y := by simp }

/-- The cluster modular group `Γ_{G,S}` for `G = SL_m`: the cluster modular group of the seed of
`(X_{PGL_m, S}, A_{SL_m, S})` at an ideal triangulation `Δ` of `S`. The source defines it for every
split simply connected group `G`; only `SL_m` is treated here.

See more: fock-goncharov-cluster-ensembles p.14 -/
abbrev clusterModularGroup : Type := (Δ.fockGoncharovSeed m).ClusterModularGroup

end CombinatorialTriangulation
