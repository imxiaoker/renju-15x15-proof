import Lake
open Lake DSL
package «h9lower» where
  version := v!"0.1.0"
  precompileModules := true
-- Compile the very same source modules as the upper project.
-- Keep the 35 large attack tables out of the defense checker's shared library.
lean_lib Renju where
  srcDir := "UpperProof"
  roots := #[`Renju, `Upper]
  globs := #[.one `Renju, .submodules `Renju, .submodules `Upper]

lean_lib Cases where
  srcDir := "UpperProof"


@[default_target]
lean_lib Lower
