import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.CellWedgeGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.FreeCells
import Canon.Other.Proofs.Lemmas.StableHomotopy.KillHomotopy

/-!
# Orthogonality in the Borel homotopy category

A Borel spectrum without stable homotopy below a degree has one class of maps to one without
stable homotopy from that degree on, as the functor killing stable homotopy from the degree on is
natural. When the target also has stable homotopy in that degree, there is still one class as
soon as every equivariant homomorphism between the groups in that degree vanishes: a free wedge of
spheres onto the group of the source is equivariantly null in the target.

## Main statements

* `Canon.StableHomotopy.subsingleton_borelClasses_of_orthogonal`
* `Canon.StableHomotopy.subsingleton_borelClasses_of_hom`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy Spectrum CellWedge
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G] {X T : BorelSpectrum G}

/-- The functor killing stable homotopy from a degree on, on Borel spectra. -/
private abbrev killBorel (G : Type) [Group G] [Finite G] (m : ℕ) :
    BorelSpectrum G ⥤ BorelSpectrum G :=
  (killAbove m).mapAction G

/-- The natural map into the killed spectrum, equivariant by naturality. -/
private def toKillBorel (m : ℕ) : 𝟭 (BorelSpectrum G) ⟶ killBorel G m where
  app X := { hom := (toKillAbove m).app X.V, comm := fun g => (toKillAbove m).naturality (X.ρ g) }
  naturality _ _ φ := Action.Hom.ext ((toKillAbove m).naturality φ.hom)

variable {m : ℕ}

/-- A source without stable homotopy below `m` has one class of maps to a target without stable
homotopy from `m` on. -/
theorem subsingleton_borelClasses_of_orthogonal
    (hX : ∀ k < (m : ℤ), Subsingleton (X.V.StableHomotopyGroup k))
    (hT : ∀ k ≥ (m : ℤ), Subsingleton (T.V.StableHomotopyGroup k)) :
    Subsingleton (BorelHomotopyClasses X T) := by
  let Q := (borelEquivalences G).Q
  let L : BorelHomotopyCategory G ⥤ BorelHomotopyCategory G :=
    Localization.Construction.lift (killBorel G m ⋙ Q)
      fun _ _ φ h => MorphismProperty.Q_inverts (borelEquivalences G) _ (killAbove_map_mem h)
  let η : Q ⋙ 𝟭 (BorelHomotopyCategory G) ⟶ Q ⋙ L :=
    { app := fun Y => Q.map ((toKillBorel m).app Y)
      naturality := fun Y Z φ => by
        change Q.map φ ≫ Q.map _ = Q.map _ ≫ Q.map ((killBorel G m).map φ)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg Q.map ((toKillBorel m).naturality φ) }
  let τ : 𝟭 (BorelHomotopyCategory G) ⟶ L := Localization.Construction.natTransExtension η
  have he : ∀ Y, τ.app (Q.obj Y) = Q.map ((toKillBorel m).app Y) := fun Y =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension η) Y
  have hz : ∀ k, Subsingleton (((killBorel G m).obj X).V.StableHomotopyGroup k) := fun k =>
    (lt_or_ge k m).elim
      (fun hk =>
        haveI : Subsingleton (((𝟭 Spectrum).obj X.V).StableHomotopyGroup k) := hX k hk
        (bijective_toKillAbove (E := X.V) hk).surjective.subsingleton)
      fun hk => subsingleton_killAbove hk
  have hi : borelEquivalences G ((toKillBorel m).app T) := fun k => by
    rcases lt_or_ge k (m : ℤ) with hk | hk
    · exact bijective_toKillAbove hk
    · exact ⟨fun a b _ => (hT k hk).elim a b,
        fun b => ⟨.mk ⟨(-k).toNat, k.toNat, by omega, GenLoop.const⟩,
          (subsingleton_killAbove hk).elim _ _⟩⟩
  have : IsIso (τ.app (Q.obj T)) := by
    rw [he]
    exact MorphismProperty.Q_inverts _ _ hi
  refine ⟨fun u v => (cancel_mono (τ.app (Q.obj T))).1 ?_⟩
  refine (τ.naturality u).trans (Eq.trans ?_ (τ.naturality v).symm)
  exact congrArg (τ.app _ ≫ ·) ((subsingleton_borelClasses_of_acyclic hz).elim (L.map u) (L.map v))

/-- A source without stable homotopy below `m` has one class of maps to a target without stable
homotopy above `m` when every equivariant homomorphism of the groups in degree `m` is zero. -/
theorem subsingleton_borelClasses_of_hom
    (hX : ∀ k < (m : ℤ), Subsingleton (X.V.StableHomotopyGroup k))
    (hT : ∀ k > (m : ℤ), Subsingleton (T.V.StableHomotopyGroup k))
    (h : ∀ f : X.V.StableHomotopyGroup m →+ T.V.StableHomotopyGroup m,
      (∀ g c, f (stableHomotopyMap (show X.V ⟶ X.V from X.ρ g) m c) =
        stableHomotopyMap (show T.V ⟶ T.V from T.ρ g) m (f c)) → f = 0) :
    Subsingleton (BorelHomotopyClasses X T) := by
  let Q := (borelEquivalences G).Q
  suffices key : ∀ u : BorelHomotopyClasses X T, u = Q.map (trivialBorelMap X T) from
    ⟨fun u v => (key u).trans (key v).symm⟩
  intro u
  obtain ⟨X', s, f, hs, hu⟩ := exists_roof u
  have hX' : ∀ k < (m : ℤ), Subsingleton (X'.V.StableHomotopyGroup k) := fun k hk =>
    have := hX k hk
    (hs k).injective.subsingleton
  have hf : ∀ c, stableHomotopyMap f.hom m c = 0 := by
    let iso := AddEquiv.ofBijective ((homotopyGroupFunctor m).map s.hom).hom (hs m)
    let F : X.V.StableHomotopyGroup m →+ T.V.StableHomotopyGroup m :=
      (AddMonoidHom.mk' (stableHomotopyMap f.hom m) (stableHomotopyMap_add _)).comp
        iso.symm.toAddMonoidHom
    have hF : F = 0 := h F fun g c => by
      obtain ⟨c, rfl⟩ := (hs m).surjective c
      have e : stableHomotopyMap (show X.V ⟶ X.V from X.ρ g) m (stableHomotopyMap s.hom m c) =
          stableHomotopyMap s.hom m (stableHomotopyMap (show X'.V ⟶ X'.V from X'.ρ g) m c) :=
        (stableHomotopyMap_square (s.comm g) m c).symm
      show stableHomotopyMap f.hom m (iso.symm _) =
        stableHomotopyMap _ m (stableHomotopyMap f.hom m (iso.symm _))
      rw [e]
      refine (congrArg (stableHomotopyMap f.hom m) (iso.symm_apply_apply _)).trans
        (Eq.trans ?_ (congrArg (fun x => stableHomotopyMap (show T.V ⟶ T.V from T.ρ g) m
          (stableHomotopyMap f.hom m x)) (iso.symm_apply_apply c)).symm)
      exact stableHomotopyMap_square (f.comm g) m c
    intro c
    refine Eq.trans (congrArg (stableHomotopyMap f.hom m) (iso.symm_apply_apply c)).symm ?_
    exact DFunLike.congr_fun hF _
  choose a ha han using fun c => exists_rep_null f.hom (hf c)
  let e := freeCellDesc (G := G) (Y := X') (level := fun c => (a c).index)
    (dim := fun c => (a c).dim) fun c => (a c).loop
  obtain ⟨H, h₀, h₁⟩ := exists_nullhomotopy_freeCellDesc (fun c => (a c).loop) f han
  have hP : ∀ k < (m : ℤ), Subsingleton ((freeCellWedge G (fun c => (a c).index)
      fun c => (a c).dim).V.StableHomotopyGroup k) := fun k hk =>
    subsingleton_cellWedge fun p => by
      show k < ((a p.2).dim : ℤ) - (a p.2).index
      have := (a p.2).dim_eq
      omega
  have hs₁ : Function.Surjective (stableHomotopyMap e.hom m) := fun c => by
    refine ⟨cellClass (level := fun p : G × X'.V.StableHomotopyGroup m => (a p.2).index)
      (dim := fun p => (a p.2).dim) (1, c) (a c).dim_eq, ?_⟩
    refine (stableHomotopyMap_cellClass _ (1, c) (a c).dim_eq).trans (Eq.trans ?_ (ha c))
    show StableHomotopyGroup.mk ⟨_, _, _, mapLoop (show X'.V ⟶ X'.V from X'.ρ 1) (a c).loop⟩ = _
    rw [map_one]
    rfl
  have hC : ∀ k < ((m + 1 : ℕ) : ℤ), Subsingleton ((borelCofibre e).V.StableHomotopyGroup k) :=
    fun k hk => by
      refine Spectrum.subsingleton_cofibre e.hom ?_
        fun a b _ => (hP (k - 1) (by push_cast at hk; omega)).elim a b
      rcases (show k < (m : ℤ) ∨ k = m by push_cast at hk; omega) with hk' | rfl
      · exact fun c => ⟨.mk ⟨(-k).toNat, k.toNat, by omega, GenLoop.const⟩, (hX' k hk').elim _ _⟩
      · exact hs₁
  have hg := (subsingleton_borelClasses_of_orthogonal hC
    fun k hk => hT k (by push_cast at hk; omega)).elim
    (Q.map (borelCofibreDesc e f H h₀ h₁)) (Q.map (trivialBorelMap _ _))
  have : IsIso (Q.map s) := MorphismProperty.Q_inverts _ _ hs
  refine (cancel_epi (Q.map s)).1 (hu.trans ?_)
  rw [← borelCofibreInclusion_desc e f H h₀ h₁, Functor.map_comp, hg, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg Q.map (Action.Hom.ext (Spectrum.Hom.ext rfl))

end StableHomotopy

end Canon

end
