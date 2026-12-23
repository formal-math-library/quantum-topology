import Canon.Other.Proofs.Lemmas.StableHomotopy.Fractions

/-!
# Right fractions in the Borel homotopy category

The homotopy pullback of equivariant maps carries the action on its three pieces. So every
morphism of the Borel homotopy category is a right fraction of equivariant maps, and two such
maps with one class are equivariantly homotopic after precomposition with a Borel equivalence.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open Spectrum (pullbackSquare pullbackFst pullbackSnd pullbackHomotopy)

variable {G : Type} [Group G] [Finite G] {X Y Z : BorelSpectrum G}

instance : (borelEquivalences G).IsMultiplicative where
  id_mem X := MorphismProperty.id_mem stableEquivalences X.V
  comp_mem f g hf hg := MorphismProperty.comp_mem stableEquivalences f.hom g.hom hf hg

/-- An element acting on the homotopy pullback of equivariant maps. -/
def borelPullbackAction (f : X ⟶ Z) (s : Y ⟶ Z) (g : G) :
    pullbackSquare f.hom s.hom ⟶ pullbackSquare f.hom s.hom :=
  Spectrum.pullbackLift f.hom s.hom (pullbackFst _ _ ≫ X.ρ g) (pullbackSnd _ _ ≫ Y.ρ g)
    (pullbackHomotopy _ _ ≫ Spectrum.pathsMap (Z.ρ g))
    (by rw [Category.assoc, Spectrum.pathsMap_comp_pathsEval, ← Category.assoc,
      Spectrum.pullbackHomotopy_zero, Category.assoc, Category.assoc, f.comm g])
    (by rw [Category.assoc, Spectrum.pathsMap_comp_pathsEval, ← Category.assoc,
      Spectrum.pullbackHomotopy_one, Category.assoc, Category.assoc, s.comm g])

/-- The homotopy pullback of equivariant maps, with the action on its three pieces. -/
def borelPullback (f : X ⟶ Z) (s : Y ⟶ Z) : BorelSpectrum G where
  V := pullbackSquare f.hom s.hom
  ρ :=
    { toFun := borelPullbackAction f s
      map_one' := by
        refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun
          (p : Spectrum.PullbackSpace f.hom s.hom n) =>
          Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (ContinuousMap.ext fun u => ?_)))
        · exact DFunLike.congr_fun (congrArg (fun a : X.V ⟶ X.V => a.app n) (map_one X.ρ)) p.1.1.1
        · exact DFunLike.congr_fun (congrArg (fun a : Y.V ⟶ Y.V => a.app n) (map_one Y.ρ)) p.1.1.2
        · exact DFunLike.congr_fun (congrArg (fun a : Z.V ⟶ Z.V => a.app n) (map_one Z.ρ))
            (p.1.2 u)
      map_mul' := fun g h => by
        refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun
          (p : Spectrum.PullbackSpace f.hom s.hom n) =>
          Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (ContinuousMap.ext fun u => ?_)))
        · exact DFunLike.congr_fun
            (congrArg (fun a : X.V ⟶ X.V => a.app n) (map_mul X.ρ g h)) p.1.1.1
        · exact DFunLike.congr_fun
            (congrArg (fun a : Y.V ⟶ Y.V => a.app n) (map_mul Y.ρ g h)) p.1.1.2
        · exact DFunLike.congr_fun
            (congrArg (fun a : Z.V ⟶ Z.V => a.app n) (map_mul Z.ρ g h)) (p.1.2 u) }

/-- The equivariant map into the homotopy pullback given by two maps and an equivariant homotopy
of the composites. -/
def borelPullbackLift (f : X ⟶ Z) (s : Y ⟶ Z) {W : BorelSpectrum G} (a : W ⟶ X) (b : W ⟶ Y)
    (H : W ⟶ borelPaths Z) (h₀ : H.hom ≫ Z.V.pathsEval 0 = a.hom ≫ f.hom)
    (h₁ : H.hom ≫ Z.V.pathsEval 1 = b.hom ≫ s.hom) : W ⟶ borelPullback f s where
  hom := Spectrum.pullbackLift f.hom s.hom a.hom b.hom H.hom h₀ h₁
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => Subtype.ext (Prod.ext
    (Prod.ext
      (DFunLike.congr_fun (congrArg (fun c : W.V ⟶ X.V => c.app n) (a.comm g)) x)
      (DFunLike.congr_fun (congrArg (fun c : W.V ⟶ Y.V => c.app n) (b.comm g)) x))
    (DFunLike.congr_fun (congrArg (fun c : W.V ⟶ Z.V.paths => c.app n) (H.comm g)) x)))

/-- The projection of the equivariant homotopy pullback to the first factor. -/
def borelPullbackFst (f : X ⟶ Z) (s : Y ⟶ Z) : borelPullback f s ⟶ X where
  hom := pullbackFst f.hom s.hom
  comm _ := rfl

/-- The projection of the equivariant homotopy pullback to the second factor. -/
def borelPullbackSnd (f : X ⟶ Z) (s : Y ⟶ Z) : borelPullback f s ⟶ Y where
  hom := pullbackSnd f.hom s.hom
  comm _ := rfl

/-- Every cospan with a Borel equivalence is completed to a square commuting up to equivariant
homotopy with a Borel equivalence opposite to it. -/
theorem exists_borelHomotopic_square (f : X ⟶ Z) (s : Y ⟶ Z) (hs : borelEquivalences G s) :
    ∃ (X' : BorelSpectrum G) (s' : X' ⟶ X) (f' : X' ⟶ Y), borelEquivalences G s' ∧
      AreBorelHomotopic (s' ≫ f) (f' ≫ s) :=
  ⟨_, borelPullbackFst f s, borelPullbackSnd f s, Spectrum.pullbackFst_mem f.hom hs,
    ⟨{ hom := pullbackHomotopy f.hom s.hom, comm := fun _ => rfl },
      Spectrum.pullbackHomotopy_zero _ _, Spectrum.pullbackHomotopy_one _ _⟩⟩

/-- Every morphism of the Borel homotopy category is a right fraction of equivariant maps. -/
theorem exists_roof (u : BorelHomotopyClasses X Y) :
    ∃ (X' : BorelSpectrum G) (s : X' ⟶ X) (f : X' ⟶ Y), borelEquivalences G s ∧
      (borelEquivalences G).Q.map s ≫ u = (borelEquivalences G).Q.map f :=
  exists_rightFraction_of_squares (borelEquivalences G)
    (fun ⦃A B⦄ => AreBorelHomotopic (X := A) (Y := B))
    (fun ⟨H, h₀, h₁⟩ => borel_Q_map_eq_of_homotopy H h₀ h₁) exists_borelHomotopic_square u

/-- Equivariant maps with one class in the Borel homotopy category are equivariantly homotopic
after precomposition with a Borel equivalence. -/
theorem exists_homotopic_of_Q_map_eq {f g : X ⟶ Y}
    (h : (borelEquivalences G).Q.map f = (borelEquivalences G).Q.map g) :
    ∃ (X' : BorelSpectrum G) (s : X' ⟶ X), borelEquivalences G s ∧
      AreBorelHomotopic (s ≫ f) (s ≫ g) := by
  refine exists_rel_comp_of_Q_map_eq (borelEquivalences G)
    (fun ⦃A B⦄ => AreBorelHomotopic (X := A) (Y := B)) ?_ exists_borelHomotopic_square ?_ h
  · intro A B φ ψ ⟨H, h₀, h₁⟩ hφ k
    exact (Spectrum.AreHomotopicMaps.stableHomotopyMap_eq ⟨H.hom, h₀, h₁⟩ k) ▸ hφ k
  rintro A B D a b s hs ⟨H, h₀, h₁⟩
  obtain ⟨K, k₀, k₁⟩ := AreBorelHomotopic.refl s
  let d : B ⟶ borelPullback s s :=
    borelPullbackLift s s (𝟙 B) (𝟙 B) K (k₀.trans (Category.id_comp _).symm)
      (k₁.trans (Category.id_comp _).symm)
  have hd : borelEquivalences G d :=
    Spectrum.mem_of_comp_eq_id (p := pullbackFst s.hom s.hom) rfl
      (Spectrum.pullbackFst_mem s.hom hs)
  obtain ⟨A', t, v, ht, hr⟩ :=
    exists_borelHomotopic_square (borelPullbackLift s s a b H h₀ h₁) d hd
  have h₁' : AreBorelHomotopic (t ≫ a) v := hr.comp_right (borelPullbackFst s s)
  have h₂' : AreBorelHomotopic (t ≫ b) v := hr.comp_right (borelPullbackSnd s s)
  exact ⟨A', t, ht, h₁'.trans h₂'.symm⟩

end StableHomotopy

end Canon

end
