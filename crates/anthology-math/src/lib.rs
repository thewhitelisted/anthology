#[cfg(panic = "abort")]
compile_error!(
    "anthology-math relies on catch_unwind to turn MiTeX parser panics into math errors; build with panic = \"unwind\""
);
