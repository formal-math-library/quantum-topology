import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.TransitionDomain
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Gluing
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Pentagon
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Glued

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.PositiveSpace

variable {X : PositiveSpace.{0}} {α₀ : X.G}

/-- When `transitionDomain c d` is non-empty, the gluing map `transitionOn c d` on it is compatible
with the transition `ψ_{f_d ≫ f_c⁻¹}`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the gluing maps are required to agree with the birational transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem isCompatible_transitionOn (c d : Σ α : X.G, α ⟶ α₀) [Nonempty (transitionDomain c d)] :
    IsCompatible c d (transitionDomain c d).ι (transitionOn c d) :=
  transitionOn_functionFieldPullback c d

/-- An open `U ⊆ H_d` carrying an open immersion `φ : U → H_c` compatible with the transition lies
in `transitionDomain c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem le_transitionDomain_of_isCompatible (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ]
    (h : IsCompatible c d U.ι φ) : U ≤ transitionDomain c d :=
  le_transitionDomain c d U φ h

variable (X α₀) in
/-- The loci of the transitions of a positive space, built from the supremum of the admissible
opens: the domain of the transition from `d` to `c` is `transitionDomain c d`, its map
`transitionOn c d`. It needs that every `transitionDomain c d` be non-empty (the hypothesis `h`,
which is not proved in this file or its imports for a general positive space; see
`GluedScheme.transitionLoci` for a source of it).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the charts are glued along the loci on which the transition maps are defined.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def transitionLoci (h : ∀ c d : Σ α : X.G, α ⟶ α₀, Nonempty (transitionDomain c d)) :
    X.TransitionLoci α₀ where
  domain := transitionDomain
  nonempty_domain := h
  map := transitionOn
  isOpenImmersion_map _ _ := inferInstance
  isCompatible_map c d :=
    haveI := h c d
    isCompatible_transitionOn c d
  le_domain c d U _ φ _ hφ := le_transitionDomain_of_isCompatible c d U φ hφ

/-- The domains of `transitionLoci` are the opens `transitionDomain c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
@[simp]
theorem transitionLoci_domain (h : ∀ c d : Σ α : X.G, α ⟶ α₀, Nonempty (transitionDomain c d))
    (c d : Σ α : X.G, α ⟶ α₀) : (transitionLoci X α₀ h).domain c d = transitionDomain c d :=
  rfl

/-- The maps of `transitionLoci` are the gluing maps `transitionOn c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
@[simp]
theorem transitionLoci_map (h : ∀ c d : Σ α : X.G, α ⟶ α₀, Nonempty (transitionDomain c d))
    (c d : Σ α : X.G, α ⟶ α₀) : (transitionLoci X α₀ h).map c d = transitionOn c d :=
  rfl

/-- The two readings of the transition on function fields agree: `transitionFunctionField c d` (a
ring map) is the ring isomorphism `transitionPullback c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionFunctionField_apply (c d : Σ α : X.G, α ⟶ α₀)
    (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    transitionFunctionField c d F = transitionPullback c d F :=
  rfl

/-- A non-empty open `U ⊆ H_d` is admissible for the transition exactly when it carries an open
immersion into `H_c` compatible with the transition: the two readings of the hypothesis of the
`maximal` clause agree.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem isAdmissibleOpen_iff (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U] :
    IsAdmissibleOpen c d U ↔ ∃ (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ)
      (_ : IsOpenImmersion φ), IsCompatible c d U.ι φ :=
  ⟨fun ⟨_, φ, hφ, h⟩ => ⟨φ, hφ, h⟩, fun ⟨φ, hφ, h⟩ => ⟨inferInstance, φ, hφ, h⟩⟩

/-- The transitions of the overlaps of `transitionLoci` are the transition maps
`transitionMap c d : transitionDomain d c → transitionDomain c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionLoci_trans (h : ∀ c d : Σ α : X.G, α ⟶ α₀, Nonempty (transitionDomain c d))
    (c d : Σ α : X.G, α ⟶ α₀) : (transitionLoci X α₀ h).trans c d = transitionMap c d :=
  (cancel_mono (transitionDomain c d).ι).1
    (((transitionLoci X α₀ h).trans_ι c d).trans (transitionMap_ι c d).symm)

namespace TransitionLoci

variable (L : X.TransitionLoci α₀)

/-- The domain of any term of `TransitionLoci` lies in `transitionDomain c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem domain_le_transitionDomain (c d : Σ α : X.G, α ⟶ α₀) :
    L.domain c d ≤ transitionDomain c d :=
  le_transitionDomain_of_isCompatible c d _ (L.map c d) (L.isCompatible_map c d)

/-- `transitionDomain c d` lies in the domain of any term of `TransitionLoci`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionDomain_le_domain (c d : Σ α : X.G, α ⟶ α₀) :
    transitionDomain c d ≤ L.domain c d := by
  refine sSup_le ?_
  rintro U ⟨_, φ, _, hφ⟩
  exact L.le_domain c d U φ hφ

/-- The domain of any term of `TransitionLoci` is `transitionDomain c d`: the loci are fixed by the
positive space alone.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the charts are glued along the loci on which the transition maps are defined.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem domain_eq (c d : Σ α : X.G, α ⟶ α₀) : L.domain c d = transitionDomain c d :=
  le_antisymm (L.domain_le_transitionDomain c d) (L.transitionDomain_le_domain c d)

/-- The map of any term of `TransitionLoci` is `transitionOn c d`, restricted to its domain.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem map_eq (c d : Σ α : X.G, α ⟶ α₀) :
    L.map c d = (torusScheme ℤ (X.ψ.obj d.1).Λ).homOfLE (L.domain_le_transitionDomain c d) ≫
      transitionOn c d :=
  (homOfLE_transitionOn c d _ (L.map c d) (L.isCompatible_map c d)).symm

/-- A term of `TransitionLoci` makes every `transitionDomain c d` non-empty.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem nonempty_transitionDomain (L : X.TransitionLoci α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    Nonempty (transitionDomain c d) := by
  obtain ⟨x⟩ := L.nonempty_domain c d
  exact ⟨⟨x.1, L.domain_le_transitionDomain c d x.2⟩⟩

/-- Every term of `TransitionLoci` is the one built from `transitionDomain` and `transitionOn`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem eq_transitionLoci : L = transitionLoci X α₀ L.nonempty_transitionDomain := by
  have hm := L.map_eq
  have hd : L.domain = transitionDomain := funext fun c => funext fun d => L.domain_eq c d
  cases L with
  | mk domain map _ _ => ?_
  subst hd
  have hm' : map = transitionOn := funext fun c => funext fun d =>
    (hm c d).trans (by rw [Scheme.homOfLE_rfl, Category.id_comp])
  subst hm'
  rfl

/-- There is at most one term of `TransitionLoci` for a positive space and a base object.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem subsingleton : Subsingleton (X.TransitionLoci α₀) :=
  ⟨fun L L' => L.eq_transitionLoci.trans L'.eq_transitionLoci.symm⟩

end TransitionLoci

variable (X α₀) in
/-- The loci of the transitions exist exactly when every `transitionDomain c d` is non-empty.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem nonempty_transitionLoci_iff :
    Nonempty (X.TransitionLoci α₀) ↔
      ∀ c d : Σ α : X.G, α ⟶ α₀, Nonempty (transitionDomain c d) :=
  ⟨fun ⟨L⟩ => L.nonempty_transitionDomain, fun h => ⟨transitionLoci X α₀ h⟩⟩

namespace GluedScheme

/-- The loci of the transitions given by a gluing `X*`: domains `transitionDomain c d`, maps
`transitionOn c d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the charts are glued along the loci on which the transition maps are defined.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def transitionLoci (G : X.GluedScheme α₀) : X.TransitionLoci α₀ :=
  PositiveSpace.transitionLoci X α₀ G.nonempty_transitionDomain

/-- The domains of the loci given by a gluing are its opens `U_{cd}`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionLoci_domain (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    G.transitionLoci.domain c d = G.overlap c d :=
  (G.overlap_eq_transitionDomain c d).symm

/-- The charts of a gluing are related by the maps of its loci: `ι ≫ ψ*_d = map c d ≫ ψ*_c` on
`transitionDomain c d` (the `maximal` clause).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the gluing maps are required to agree with the birational transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem map_chart (G : X.GluedScheme α₀) (c d : Σ α : X.G, α ⟶ α₀) :
    (G.transitionLoci.domain c d).ι ≫ G.chart d = G.transitionLoci.map c d ≫ G.chart c :=
  haveI := G.nonempty_transitionDomain c d
  G.maximal c d _ (transitionOn c d) (transitionOn_functionFieldPullback c d)

end GluedScheme

end AlgebraicGeometry.PositiveSpace
