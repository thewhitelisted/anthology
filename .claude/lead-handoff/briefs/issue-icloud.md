When the index reads a note at the same moment iCloud evicts it, the read can trigger a download of the file. Refusing that download needs `setiopolicy_np` (IOPOL_TYPE_VFS_MATERIALIZE_DATALESS_FILES), which is FFI and so `unsafe`. For v1 the owner accepted the race and kept zero `unsafe`: the cost is a rare, harmless re-download of an evicted note.

Follow-up: decide whether a narrow, audited `unsafe` exception for that single call is worth it after v1, or whether a safe wrapper crate exists. Found during review of #106.
