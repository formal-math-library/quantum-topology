import Canon.Skein.Cluster.FockGoncharov.ModularGroup

noncomputable section

namespace ClusterEnsemble.LatticeSeed.ModularGroupTrivialChecks

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
  (K : Type*) [CommRing K]

/-- Stepwise domain of `c^x`: the X-map of `c` followed by a step `e` sends `x` to `y` iff the
X-map of `c` sends `x` to some `z` and that of `e` sends `z` to `y`.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem toriMap_cons_fst_eq_some_iff {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (e : t.ClusterStep u) (x y : Λ →+ Additive Kˣ) :
    (ClusterTransformation.toriMap K (c.cons e : s.ClusterTransformation u)).1 x = some y ↔
      ∃ z, (c.toriMap K).1 x = some z ∧ ClusterStep.xMap K e z = some y :=
  Option.bind_eq_some_iff

/-- Stepwise domain of `c^a`: the A-map of `c` followed by a step `e` sends `a` to `b` iff the
A-map of `c` sends `a` to some `z` and that of `e` sends `z` to `b`.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem toriMap_cons_snd_eq_some_iff {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (e : t.ClusterStep u) (a : s.quasidualLattice →+ Additive Kˣ)
    (b : u.quasidualLattice →+ Additive Kˣ) :
    (ClusterTransformation.toriMap K (c.cons e : s.ClusterTransformation u)).2 a = some b ↔
      ∃ z, (c.toriMap K).2 a = some z ∧ ClusterStep.aMap K e z = some b :=
  Option.bind_eq_some_iff

/-- Stepwise domain of `c^x`, as a domain: the X-map of `c` followed by a step `e` is defined at
`x` iff the X-map of `c` is defined at `x`, with a value `z` at which the X-map of `e` is defined.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem toriMap_cons_fst_isSome_iff {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (e : t.ClusterStep u) (x : Λ →+ Additive Kˣ) :
    ((ClusterTransformation.toriMap K (c.cons e : s.ClusterTransformation u)).1 x).isSome ↔
      ∃ z, (c.toriMap K).1 x = some z ∧ (ClusterStep.xMap K e z).isSome := by
  show (((c.toriMap K).1 x).bind (ClusterStep.xMap K e)).isSome ↔ _
  cases (c.toriMap K).1 x <;> simp

/-- Stepwise domain of `c^a`, as a domain: the A-map of `c` followed by a step `e` is defined at
`a` iff the A-map of `c` is defined at `a`, with a value `z` at which the A-map of `e` is defined.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem toriMap_cons_snd_isSome_iff {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (e : t.ClusterStep u) (a : s.quasidualLattice →+ Additive Kˣ) :
    ((ClusterTransformation.toriMap K (c.cons e : s.ClusterTransformation u)).2 a).isSome ↔
      ∃ z, (c.toriMap K).2 a = some z ∧ (ClusterStep.aMap K e z).isSome := by
  show (((c.toriMap K).2 a).bind (ClusterStep.aMap K e)).isSome ↔ _
  cases (c.toriMap K).2 a <;> simp

/-- Stepwise domain of a composite, on X-tori: `c` then `d` sends `x` to `y` iff `c` sends `x`
to some `z` and `d` sends `z` to `y`.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem toriMap_comp_fst_eq_some_iff {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (d : t.ClusterTransformation u) (x y : Λ →+ Additive Kˣ) :
    (ClusterTransformation.toriMap K (c.comp d : s.ClusterTransformation u)).1 x = some y ↔
      ∃ z, (c.toriMap K).1 x = some z ∧ (d.toriMap K).1 z = some y := by
  have key : ∀ {v : LatticeSeed I Λ} (d : t.ClusterTransformation v),
      (ClusterTransformation.toriMap K (c.comp d : s.ClusterTransformation v)).1 x =
        ((c.toriMap K).1 x).bind (d.toriMap K).1 := by
    intro v d
    induction d with
    | nil => show (c.toriMap K).1 x = _; cases (c.toriMap K).1 x <;> rfl
    | cons d e ih =>
      simp only [Quiver.Path.comp_cons, ClusterTransformation.toriMap, ih, Option.bind_assoc]
  rw [key]
  exact Option.bind_eq_some_iff

/-- Stepwise domain of a composite, on A-tori: `c` then `d` sends `a` to `b` iff `c` sends `a`
to some `z` and `d` sends `z` to `b`.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem toriMap_comp_snd_eq_some_iff {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (d : t.ClusterTransformation u) (a : s.quasidualLattice →+ Additive Kˣ)
    (b : u.quasidualLattice →+ Additive Kˣ) :
    (ClusterTransformation.toriMap K (c.comp d : s.ClusterTransformation u)).2 a = some b ↔
      ∃ z, (c.toriMap K).2 a = some z ∧ (d.toriMap K).2 z = some b := by
  have key : ∀ {v : LatticeSeed I Λ} (d : t.ClusterTransformation v),
      (ClusterTransformation.toriMap K (c.comp d : s.ClusterTransformation v)).2 a =
        ((c.toriMap K).2 a).bind (d.toriMap K).2 := by
    intro v d
    induction d with
    | nil => show (c.toriMap K).2 a = _; cases (c.toriMap K).2 a <;> rfl
    | cons d e ih =>
      simp only [Quiver.Path.comp_cons, ClusterTransformation.toriMap, ih, Option.bind_assoc]
  rw [key]
  exact Option.bind_eq_some_iff

/-- Identity equivalence, on X-tori: a seed isomorphism `s → s` with `σ = 1` is defined at every
`K`-point `x` of the X-torus and sends it to itself.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem xMap_iso_one {s : LatticeSeed I Λ} (e : s.Iso s) (he : e.σ = 1)
    (x : Λ →+ Additive Kˣ) :
    ClusterStep.xMap K (ClusterStep.iso e : s.ClusterStep s) x = some x := by
  simp only [ClusterStep.xMap, Option.some.injEq]
  rw [he, show Equiv.symm (1 : Equiv.Perm I) = Equiv.refl _ from rfl, Module.Basis.equiv_refl]
  rfl

/-- Identity equivalence, on A-tori: a seed isomorphism `s → s` with `σ = 1` is defined at every
`K`-point `a` of the A-torus and sends it to itself.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem aMap_iso_one {s : LatticeSeed I Λ} (e : s.Iso s) (he : e.σ = 1)
    (a : s.quasidualLattice →+ Additive Kˣ) :
    ClusterStep.aMap K (ClusterStep.iso e : s.ClusterStep s) a = some a := by
  simp only [ClusterStep.aMap, Option.some.injEq]
  rw [he, show Equiv.symm (1 : Equiv.Perm I) = Equiv.refl _ from rfl, Module.Basis.equiv_refl]
  rfl

/-- Identity equivalence: the loop `s → s` made of one seed isomorphism with `σ = 1` is a trivial
seed cluster transformation.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem isTrivial_iso_one {s : LatticeSeed I Λ} (e : s.Iso s) (he : e.σ = 1) :
    ClusterTransformation.IsTrivial
      (Quiver.Path.nil.cons (ClusterStep.iso e : s ⟶ s) : s.ClusterTransformation s) := by
  intro L _
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · have h' : ClusterStep.xMap L (ClusterStep.iso e : s.ClusterStep s) x = some y := h
    rw [xMap_iso_one L e he] at h'
    exact (Option.some.inj h').symm
  · have h' : ClusterStep.aMap L (ClusterStep.iso e : s.ClusterStep s) a = some b := h
    rw [aMap_iso_one L e he] at h'
    exact (Option.some.inj h').symm

end ClusterEnsemble.LatticeSeed.ModularGroupTrivialChecks
