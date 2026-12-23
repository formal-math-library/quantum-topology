import Canon.Geometry.Manifold.Instances.Stiefel


open Bundle Set
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace Bundle

variable {B : Type*}

def IsFiberBundle (F : Type*) [TopologicalSpace F] {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace B] (p : Z → B) : Prop :=
  ∀ b : B, ∃ e : Trivialization F p, b ∈ e.baseSet

section Norm

variable (F : Type*) (E : B → Type*) [∀ b, Norm (E b)]

def sphereBundle : Set (TotalSpace F E) :=
  {p | ‖p.2‖ = 1}

def unitDiskBundle : Set (TotalSpace F E) :=
  {p | ‖p.2‖ ≤ 1}

end Norm

section Projective

variable (K : Type*) [DivisionRing K] {F : Type*} [AddCommGroup F] [Module K F] (E : B → Type*)
  [∀ b, AddCommGroup (E b)] [∀ b, Module K (E b)]

def ProjectiveBundle (b : B) : Type _ := ℙ K (E b)

variable {K E}

def ProjectiveBundle.mk (v : {v : TotalSpace F E // v.2 ≠ 0}) :
    TotalSpace (ℙ K F) (ProjectiveBundle K E) :=
  ⟨v.1.proj, Projectivization.mk K v.1.2 v.2⟩

instance ProjectiveBundle.TotalSpace.topologicalSpace [TopologicalSpace (TotalSpace F E)] :
    TopologicalSpace (TotalSpace (ℙ K F) (ProjectiveBundle K E)) :=
  TopologicalSpace.coinduced ProjectiveBundle.mk inferInstance

end Projective

section Inner

variable [TopologicalSpace B] (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] (E : B → Type*) [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace 𝕜 (E b)] [TopologicalSpace (TotalSpace F E)] (k : ℕ)

def FlagBundle (b : B) : Type _ :=
  {L : Fin k → ℙ 𝕜 (E b) // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}

instance FlagBundle.TotalSpace.topologicalSpace :
    TopologicalSpace (TotalSpace
      {L : Fin k → ℙ 𝕜 F // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle 𝕜 E k)) :=
  TopologicalSpace.induced (fun p ↦ (p.proj, fun i ↦
    (⟨p.proj, p.2.1 i⟩ : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E)))) inferInstance

def StiefelBundle (b : B) : Type _ := OrthonormalStiefelManifold 𝕜 (E b) k

instance StiefelBundle.TotalSpace.topologicalSpace :
    TopologicalSpace (TotalSpace (OrthonormalStiefelManifold 𝕜 F k) (StiefelBundle 𝕜 E k)) :=
  TopologicalSpace.induced
    (fun p ↦ (p.proj, fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace F E))) inferInstance

def GrassmannBundle (b : B) : Type _ := Grassmannian 𝕜 (E b) k

variable {𝕜 E k}

def GrassmannBundle.span
    (p : TotalSpace (OrthonormalStiefelManifold 𝕜 F k) (StiefelBundle 𝕜 E k)) :
    TotalSpace (Grassmannian 𝕜 F k) (GrassmannBundle 𝕜 E k) :=
  ⟨p.proj, StiefelManifold.span (OrthonormalStiefelManifold.toStiefelManifold p.2)⟩

instance GrassmannBundle.TotalSpace.topologicalSpace :
    TopologicalSpace (TotalSpace (Grassmannian 𝕜 F k) (GrassmannBundle 𝕜 E k)) :=
  TopologicalSpace.coinduced GrassmannBundle.span inferInstance

end Inner

end Bundle
