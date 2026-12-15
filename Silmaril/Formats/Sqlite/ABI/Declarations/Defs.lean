module

public import Silmaril.Prelude.ScalarABI.Defs

/-! # SQLite 3.54.1 declarations

These are C object declarations for the default corpus build. The header and
the amalgamation have separate type codes. See the SQLite ABI guide for the
source pins, compile options and compiler checks.
-/

@[expose] public section
namespace Silmaril.SqliteABI

open ScalarABI (CScalar)

/-- Scalar typedefs are expanded. Pointers retain a C type name including
qualifiers and, for callbacks, the function signature. -/
inductive Atom where
  | scalar (kind : CScalar)
  | ptr (typeName : String)
  | callback (typeName : String)
  deriving Repr, DecidableEq

/-- Storage projection for x86 SysV, where these pointers have the same layout. -/
def Atom.sysv : Atom → CScalar
  | .scalar k => k
  | .ptr _ | .callback _ => .pointer

/-- Incomplete in sqlite3.h. Only the pointer has an object layout here. -/
inductive Handle where
  | db | mutex | apiRoutines | stmt | value | context | blob | str | pcache | backup
  | fts5Context | fts5Tokenizer
  deriving Repr, DecidableEq

def Handle.cName : Handle → String
  | .db => "sqlite3"
  | .mutex => "sqlite3_mutex"
  | .apiRoutines => "sqlite3_api_routines"
  | .stmt => "sqlite3_stmt"
  | .value => "sqlite3_value"
  | .context => "sqlite3_context"
  | .blob => "sqlite3_blob"
  | .str => "sqlite3_str"
  | .pcache => "sqlite3_pcache"
  | .backup => "sqlite3_backup"
  | .fts5Context => "Fts5Context"
  | .fts5Tokenizer => "Fts5Tokenizer"

def Handle.pointer (h : Handle) : Atom := .ptr (h.cName ++ " *")

/-- Non-record public typedefs in the default header. -/
inductive Alias where
  | int64 | uint64 | legacyInt64 | legacyUint64 | rtreeDbl | filename | callback | syscallPtr
  | destructorType | fts5ExtensionFunction
  deriving Repr, DecidableEq

def Alias.cName : Alias → String
  | .int64 => "sqlite3_int64"
  | .uint64 => "sqlite3_uint64"
  | .legacyInt64 => "sqlite_int64"
  | .legacyUint64 => "sqlite_uint64"
  | .rtreeDbl => "sqlite3_rtree_dbl"
  | .filename => "sqlite3_filename"
  | .callback => "sqlite3_callback"
  | .syscallPtr => "sqlite3_syscall_ptr"
  | .destructorType => "sqlite3_destructor_type"
  | .fts5ExtensionFunction => "fts5_extension_function"

def Alias.atom : Alias → Atom
  | .int64 => .scalar .longLong
  | .uint64 => .scalar .unsignedLongLong
  | .legacyInt64 => .scalar .longLong
  | .legacyUint64 => .scalar .unsignedLongLong
  | .rtreeDbl => .scalar .double
  | .filename => .ptr "const char *"
  | .callback => .callback "int (*)(void *, int, char **, char **)"
  | .syscallPtr => .callback "void (*)(void)"
  | .destructorType => .callback "void (*)(void *)"
  | .fts5ExtensionFunction => .callback "void (*)(const Fts5ExtensionApi *, Fts5Context *, sqlite3_context *, int, sqlite3_value **)"

/-- Complete struct types from sqlite3.h, including nested C tags. -/
inductive PublicStruct where
  | file | ioMethods | vfs | memMethods | vtab | indexInfo | vtabCursor | vtabModule
  | indexConstraint | indexOrderby | indexConstraintUsage | mutexMethods | pcachePage
  | pcacheMethods2 | pcacheMethods | snapshot | rtreeGeometry | rtreeQueryInfo
  | fts5ExtensionApi | fts5PhraseIter | fts5TokenizerV2 | fts5Tokenizer | fts5Api
  deriving Repr, DecidableEq

def PublicStruct.cName : PublicStruct → String
  | .file => "sqlite3_file"
  | .ioMethods => "sqlite3_io_methods"
  | .vfs => "sqlite3_vfs"
  | .memMethods => "sqlite3_mem_methods"
  | .vtab => "sqlite3_vtab"
  | .indexInfo => "sqlite3_index_info"
  | .vtabCursor => "sqlite3_vtab_cursor"
  | .vtabModule => "sqlite3_module"
  | .indexConstraint => "struct sqlite3_index_constraint"
  | .indexOrderby => "struct sqlite3_index_orderby"
  | .indexConstraintUsage => "struct sqlite3_index_constraint_usage"
  | .mutexMethods => "sqlite3_mutex_methods"
  | .pcachePage => "sqlite3_pcache_page"
  | .pcacheMethods2 => "sqlite3_pcache_methods2"
  | .pcacheMethods => "sqlite3_pcache_methods"
  | .snapshot => "sqlite3_snapshot"
  | .rtreeGeometry => "sqlite3_rtree_geometry"
  | .rtreeQueryInfo => "sqlite3_rtree_query_info"
  | .fts5ExtensionApi => "Fts5ExtensionApi"
  | .fts5PhraseIter => "Fts5PhraseIter"
  | .fts5TokenizerV2 => "fts5_tokenizer_v2"
  | .fts5Tokenizer => "fts5_tokenizer"
  | .fts5Api => "fts5_api"

/-- Selected complete struct definitions from sqlite3.c only. -/
inductive InternalStruct where
  | value | context | str | backup | funcDef | vdbeOp | walIndexHdr | cellInfo | hiddenIndexInfo
  deriving Repr, DecidableEq

def InternalStruct.cName : InternalStruct → String
  | .value => "sqlite3_value"
  | .context => "sqlite3_context"
  | .str => "sqlite3_str"
  | .backup => "sqlite3_backup"
  | .funcDef => "FuncDef"
  | .vdbeOp => "VdbeOp"
  | .walIndexHdr => "WalIndexHdr"
  | .cellInfo => "CellInfo"
  | .hiddenIndexInfo => "HiddenIndexInfo"

/-- Private unions. FuncDef.u has no C tag. -/
inductive InternalUnion where
  | memValue | p4 | funcLinks
  deriving Repr, DecidableEq

def InternalUnion.cName : InternalUnion → String
  | .memValue => "union MemValue"
  | .p4 => "union p4union"
  | .funcLinks => "__typeof__(((FuncDef *)0)->u)"

/-- A flexible array contributes alignment but no elements to the base object. -/
inductive Member where
  | atom (type : Atom)
  | array (element : CScalar) (count : Nat)
  | flex (element : Atom)
  | embedded (type : InternalUnion)
  deriving Repr, DecidableEq

local instance : Coe Atom Member := ⟨Member.atom⟩

open Atom (scalar ptr callback)

def PublicStruct.fields : PublicStruct → List (String × Member)
  | .file =>
    [("pMethods", ptr "const struct sqlite3_io_methods *")]
  | .ioMethods =>
    [("iVersion", scalar .int),
     ("xClose", callback "int (*)(sqlite3_file *)"),
     ("xRead", callback "int (*)(sqlite3_file *, void *, int, sqlite3_int64)"),
     ("xWrite", callback "int (*)(sqlite3_file *, const void *, int, sqlite3_int64)"),
     ("xTruncate", callback "int (*)(sqlite3_file *, sqlite3_int64)"),
     ("xSync", callback "int (*)(sqlite3_file *, int)"),
     ("xFileSize", callback "int (*)(sqlite3_file *, sqlite3_int64 *)"),
     ("xLock", callback "int (*)(sqlite3_file *, int)"),
     ("xUnlock", callback "int (*)(sqlite3_file *, int)"),
     ("xCheckReservedLock", callback "int (*)(sqlite3_file *, int *)"),
     ("xFileControl", callback "int (*)(sqlite3_file *, int, void *)"),
     ("xSectorSize", callback "int (*)(sqlite3_file *)"),
     ("xDeviceCharacteristics", callback "int (*)(sqlite3_file *)"),
     ("xShmMap", callback "int (*)(sqlite3_file *, int, int, int, volatile void **)"),
     ("xShmLock", callback "int (*)(sqlite3_file *, int, int, int)"),
     ("xShmBarrier", callback "void (*)(sqlite3_file *)"),
     ("xShmUnmap", callback "int (*)(sqlite3_file *, int)"),
     ("xFetch", callback "int (*)(sqlite3_file *, sqlite3_int64, int, void **)"),
     ("xUnfetch", callback "int (*)(sqlite3_file *, sqlite3_int64, void *)")]
  | .vfs =>
    [("iVersion", scalar .int),
     ("szOsFile", scalar .int),
     ("mxPathname", scalar .int),
     ("pNext", ptr "sqlite3_vfs *"),
     ("zName", ptr "const char *"),
     ("pAppData", ptr "void *"),
     ("xOpen", callback "int (*)(sqlite3_vfs *, sqlite3_filename, sqlite3_file *, int, int *)"),
     ("xDelete", callback "int (*)(sqlite3_vfs *, const char *, int)"),
     ("xAccess", callback "int (*)(sqlite3_vfs *, const char *, int, int *)"),
     ("xFullPathname", callback "int (*)(sqlite3_vfs *, const char *, int, char *)"),
     ("xDlOpen", callback "void *(*)(sqlite3_vfs *, const char *)"),
     ("xDlError", callback "void (*)(sqlite3_vfs *, int, char *)"),
     ("xDlSym", callback "void (*(*)(sqlite3_vfs *, void *, const char *))(void)"),
     ("xDlClose", callback "void (*)(sqlite3_vfs *, void *)"),
     ("xRandomness", callback "int (*)(sqlite3_vfs *, int, char *)"),
     ("xSleep", callback "int (*)(sqlite3_vfs *, int)"),
     ("xCurrentTime", callback "int (*)(sqlite3_vfs *, double *)"),
     ("xGetLastError", callback "int (*)(sqlite3_vfs *, int, char *)"),
     ("xCurrentTimeInt64", callback "int (*)(sqlite3_vfs *, sqlite3_int64 *)"),
     ("xSetSystemCall", callback "int (*)(sqlite3_vfs *, const char *, sqlite3_syscall_ptr)"),
     ("xGetSystemCall", callback "sqlite3_syscall_ptr (*)(sqlite3_vfs *, const char *)"),
     ("xNextSystemCall", callback "const char *(*)(sqlite3_vfs *, const char *)")]
  | .memMethods =>
    [("xMalloc", callback "void *(*)(int)"),
     ("xFree", callback "void (*)(void *)"),
     ("xRealloc", callback "void *(*)(void *, int)"),
     ("xSize", callback "int (*)(void *)"),
     ("xRoundup", callback "int (*)(int)"),
     ("xInit", callback "int (*)(void *)"),
     ("xShutdown", callback "void (*)(void *)"),
     ("pAppData", ptr "void *")]
  | .vtab =>
    [("pModule", ptr "const sqlite3_module *"),
     ("nRef", scalar .int),
     ("zErrMsg", ptr "char *")]
  | .indexInfo =>
    [("nConstraint", scalar .int),
     ("aConstraint", ptr "struct sqlite3_index_constraint *"),
     ("nOrderBy", scalar .int),
     ("aOrderBy", ptr "struct sqlite3_index_orderby *"),
     ("aConstraintUsage", ptr "struct sqlite3_index_constraint_usage *"),
     ("idxNum", scalar .int),
     ("idxStr", ptr "char *"),
     ("needToFreeIdxStr", scalar .int),
     ("orderByConsumed", scalar .int),
     ("estimatedCost", scalar .double),
     ("estimatedRows", scalar .longLong),
     ("idxFlags", scalar .int),
     ("colUsed", scalar .unsignedLongLong)]
  | .vtabCursor =>
    [("pVtab", ptr "sqlite3_vtab *")]
  | .vtabModule =>
    [("iVersion", scalar .int),
     ("xCreate", callback "int (*)(sqlite3 *, void *, int, const char *const *, sqlite3_vtab **, char **)"),
     ("xConnect", callback "int (*)(sqlite3 *, void *, int, const char *const *, sqlite3_vtab **, char **)"),
     ("xBestIndex", callback "int (*)(sqlite3_vtab *, sqlite3_index_info *)"),
     ("xDisconnect", callback "int (*)(sqlite3_vtab *)"),
     ("xDestroy", callback "int (*)(sqlite3_vtab *)"),
     ("xOpen", callback "int (*)(sqlite3_vtab *, sqlite3_vtab_cursor **)"),
     ("xClose", callback "int (*)(sqlite3_vtab_cursor *)"),
     ("xFilter", callback "int (*)(sqlite3_vtab_cursor *, int, const char *, int, sqlite3_value **)"),
     ("xNext", callback "int (*)(sqlite3_vtab_cursor *)"),
     ("xEof", callback "int (*)(sqlite3_vtab_cursor *)"),
     ("xColumn", callback "int (*)(sqlite3_vtab_cursor *, sqlite3_context *, int)"),
     ("xRowid", callback "int (*)(sqlite3_vtab_cursor *, sqlite3_int64 *)"),
     ("xUpdate", callback "int (*)(sqlite3_vtab *, int, sqlite3_value **, sqlite3_int64 *)"),
     ("xBegin", callback "int (*)(sqlite3_vtab *)"),
     ("xSync", callback "int (*)(sqlite3_vtab *)"),
     ("xCommit", callback "int (*)(sqlite3_vtab *)"),
     ("xRollback", callback "int (*)(sqlite3_vtab *)"),
     ("xFindFunction", callback "int (*)(sqlite3_vtab *, int, const char *, void (**)(sqlite3_context *, int, sqlite3_value **), void **)"),
     ("xRename", callback "int (*)(sqlite3_vtab *, const char *)"),
     ("xSavepoint", callback "int (*)(sqlite3_vtab *, int)"),
     ("xRelease", callback "int (*)(sqlite3_vtab *, int)"),
     ("xRollbackTo", callback "int (*)(sqlite3_vtab *, int)"),
     ("xShadowName", callback "int (*)(const char *)"),
     ("xIntegrity", callback "int (*)(sqlite3_vtab *, const char *, const char *, int, char **)")]
  | .indexConstraint =>
    [("iColumn", scalar .int),
     ("op", scalar .unsignedChar),
     ("usable", scalar .unsignedChar),
     ("iTermOffset", scalar .int)]
  | .indexOrderby =>
    [("iColumn", scalar .int),
     ("desc", scalar .unsignedChar)]
  | .indexConstraintUsage =>
    [("argvIndex", scalar .int),
     ("omit", scalar .unsignedChar)]
  | .mutexMethods =>
    [("xMutexInit", callback "int (*)(void)"),
     ("xMutexEnd", callback "int (*)(void)"),
     ("xMutexAlloc", callback "sqlite3_mutex *(*)(int)"),
     ("xMutexFree", callback "void (*)(sqlite3_mutex *)"),
     ("xMutexEnter", callback "void (*)(sqlite3_mutex *)"),
     ("xMutexTry", callback "int (*)(sqlite3_mutex *)"),
     ("xMutexLeave", callback "void (*)(sqlite3_mutex *)"),
     ("xMutexHeld", callback "int (*)(sqlite3_mutex *)"),
     ("xMutexNotheld", callback "int (*)(sqlite3_mutex *)")]
  | .pcachePage =>
    [("pBuf", ptr "void *"),
     ("pExtra", ptr "void *")]
  | .pcacheMethods2 =>
    [("iVersion", scalar .int),
     ("pArg", ptr "void *"),
     ("xInit", callback "int (*)(void *)"),
     ("xShutdown", callback "void (*)(void *)"),
     ("xCreate", callback "sqlite3_pcache *(*)(int, int, int)"),
     ("xCachesize", callback "void (*)(sqlite3_pcache *, int)"),
     ("xPagecount", callback "int (*)(sqlite3_pcache *)"),
     ("xFetch", callback "sqlite3_pcache_page *(*)(sqlite3_pcache *, unsigned int, int)"),
     ("xUnpin", callback "void (*)(sqlite3_pcache *, sqlite3_pcache_page *, int)"),
     ("xRekey", callback "void (*)(sqlite3_pcache *, sqlite3_pcache_page *, unsigned int, unsigned int)"),
     ("xTruncate", callback "void (*)(sqlite3_pcache *, unsigned int)"),
     ("xDestroy", callback "void (*)(sqlite3_pcache *)"),
     ("xShrink", callback "void (*)(sqlite3_pcache *)")]
  | .pcacheMethods =>
    [("pArg", ptr "void *"),
     ("xInit", callback "int (*)(void *)"),
     ("xShutdown", callback "void (*)(void *)"),
     ("xCreate", callback "sqlite3_pcache *(*)(int, int)"),
     ("xCachesize", callback "void (*)(sqlite3_pcache *, int)"),
     ("xPagecount", callback "int (*)(sqlite3_pcache *)"),
     ("xFetch", callback "void *(*)(sqlite3_pcache *, unsigned int, int)"),
     ("xUnpin", callback "void (*)(sqlite3_pcache *, void *, int)"),
     ("xRekey", callback "void (*)(sqlite3_pcache *, void *, unsigned int, unsigned int)"),
     ("xTruncate", callback "void (*)(sqlite3_pcache *, unsigned int)"),
     ("xDestroy", callback "void (*)(sqlite3_pcache *)")]
  | .snapshot =>
    [("hidden", .array .unsignedChar 48)]
  | .rtreeGeometry =>
    [("pContext", ptr "void *"),
     ("nParam", scalar .int),
     ("aParam", ptr "sqlite3_rtree_dbl *"),
     ("pUser", ptr "void *"),
     ("xDelUser", callback "void (*)(void *)")]
  | .rtreeQueryInfo =>
    [("pContext", ptr "void *"),
     ("nParam", scalar .int),
     ("aParam", ptr "sqlite3_rtree_dbl *"),
     ("pUser", ptr "void *"),
     ("xDelUser", callback "void (*)(void *)"),
     ("aCoord", ptr "sqlite3_rtree_dbl *"),
     ("anQueue", ptr "unsigned int *"),
     ("nCoord", scalar .int),
     ("iLevel", scalar .int),
     ("mxLevel", scalar .int),
     ("iRowid", scalar .longLong),
     ("rParentScore", scalar .double),
     ("eParentWithin", scalar .int),
     ("eWithin", scalar .int),
     ("rScore", scalar .double),
     ("apSqlParam", ptr "sqlite3_value **")]
  | .fts5ExtensionApi =>
    [("iVersion", scalar .int),
     ("xUserData", callback "void *(*)(Fts5Context *)"),
     ("xColumnCount", callback "int (*)(Fts5Context *)"),
     ("xRowCount", callback "int (*)(Fts5Context *, sqlite3_int64 *)"),
     ("xColumnTotalSize", callback "int (*)(Fts5Context *, int, sqlite3_int64 *)"),
     ("xTokenize", callback "int (*)(Fts5Context *, const char *, int, void *, int (*)(void *, int, const char *, int, int, int))"),
     ("xPhraseCount", callback "int (*)(Fts5Context *)"),
     ("xPhraseSize", callback "int (*)(Fts5Context *, int)"),
     ("xInstCount", callback "int (*)(Fts5Context *, int *)"),
     ("xInst", callback "int (*)(Fts5Context *, int, int *, int *, int *)"),
     ("xRowid", callback "sqlite3_int64 (*)(Fts5Context *)"),
     ("xColumnText", callback "int (*)(Fts5Context *, int, const char **, int *)"),
     ("xColumnSize", callback "int (*)(Fts5Context *, int, int *)"),
     ("xQueryPhrase", callback "int (*)(Fts5Context *, int, void *, int (*)(const Fts5ExtensionApi *, Fts5Context *, void *))"),
     ("xSetAuxdata", callback "int (*)(Fts5Context *, void *, void (*)(void *))"),
     ("xGetAuxdata", callback "void *(*)(Fts5Context *, int)"),
     ("xPhraseFirst", callback "int (*)(Fts5Context *, int, Fts5PhraseIter *, int *, int *)"),
     ("xPhraseNext", callback "void (*)(Fts5Context *, Fts5PhraseIter *, int *, int *)"),
     ("xPhraseFirstColumn", callback "int (*)(Fts5Context *, int, Fts5PhraseIter *, int *)"),
     ("xPhraseNextColumn", callback "void (*)(Fts5Context *, Fts5PhraseIter *, int *)"),
     ("xQueryToken", callback "int (*)(Fts5Context *, int, int, const char **, int *)"),
     ("xInstToken", callback "int (*)(Fts5Context *, int, int, const char **, int *)"),
     ("xColumnLocale", callback "int (*)(Fts5Context *, int, const char **, int *)"),
     ("xTokenize_v2", callback "int (*)(Fts5Context *, const char *, int, const char *, int, void *, int (*)(void *, int, const char *, int, int, int))")]
  | .fts5PhraseIter =>
    [("a", ptr "const unsigned char *"),
     ("b", ptr "const unsigned char *")]
  | .fts5TokenizerV2 =>
    [("iVersion", scalar .int),
     ("xCreate", callback "int (*)(void *, const char **, int, Fts5Tokenizer **)"),
     ("xDelete", callback "void (*)(Fts5Tokenizer *)"),
     ("xTokenize", callback "int (*)(Fts5Tokenizer *, void *, int, const char *, int, const char *, int, int (*)(void *, int, const char *, int, int, int))")]
  | .fts5Tokenizer =>
    [("xCreate", callback "int (*)(void *, const char **, int, Fts5Tokenizer **)"),
     ("xDelete", callback "void (*)(Fts5Tokenizer *)"),
     ("xTokenize", callback "int (*)(Fts5Tokenizer *, void *, int, const char *, int, int (*)(void *, int, const char *, int, int, int))")]
  | .fts5Api =>
    [("iVersion", scalar .int),
     ("xCreateTokenizer", callback "int (*)(fts5_api *, const char *, void *, fts5_tokenizer *, void (*)(void *))"),
     ("xFindTokenizer", callback "int (*)(fts5_api *, const char *, void **, fts5_tokenizer *)"),
     ("xCreateFunction", callback "int (*)(fts5_api *, const char *, void *, fts5_extension_function, void (*)(void *))"),
     ("xCreateTokenizer_v2", callback "int (*)(fts5_api *, const char *, void *, fts5_tokenizer_v2 *, void (*)(void *))"),
     ("xFindTokenizer_v2", callback "int (*)(fts5_api *, const char *, void **, fts5_tokenizer_v2 **)")]

def InternalUnion.fields : InternalUnion → List (String × Atom)
  | .memValue =>
    [("r", scalar .double),
     ("i", scalar .longLong),
     ("nZero", scalar .int),
     ("zPType", ptr "const char *"),
     ("pDef", ptr "FuncDef *")]
  | .p4 =>
    [("i", scalar .int),
     ("p", ptr "void *"),
     ("z", ptr "char *"),
     ("pFunc", ptr "FuncDef *"),
     ("pCtx", ptr "sqlite3_context *"),
     ("pColl", ptr "CollSeq *"),
     ("pMem", ptr "Mem *"),
     ("pVtab", ptr "VTable *"),
     ("pKeyInfo", ptr "KeyInfo *"),
     ("ai", ptr "u32 *"),
     ("pProgram", ptr "SubProgram *"),
     ("pTab", ptr "Table *"),
     ("pSubrtnSig", ptr "SubrtnSig *"),
     ("pIdx", ptr "Index *")]
  | .funcLinks =>
    [("pHash", ptr "FuncDef *"),
     ("pDestructor", ptr "FuncDestructor *")]

def InternalStruct.fields : InternalStruct → List (String × Member)
  | .value =>
    [("u", .embedded .memValue),
     ("z", ptr "char *"),
     ("n", scalar .int),
     ("flags", scalar .unsignedShort),
     ("enc", scalar .unsignedChar),
     ("eSubtype", scalar .unsignedChar),
     ("db", ptr "sqlite3 *"),
     ("szMalloc", scalar .int),
     ("uTemp", scalar .unsignedInt),
     ("zMalloc", ptr "char *"),
     ("xDel", callback "void (*)(void *)")]
  | .context =>
    [("pOut", ptr "Mem *"),
     ("pFunc", ptr "FuncDef *"),
     ("pMem", ptr "Mem *"),
     ("pVdbe", ptr "Vdbe *"),
     ("iOp", scalar .int),
     ("isError", scalar .int),
     ("enc", scalar .unsignedChar),
     ("skipFlag", scalar .unsignedChar),
     ("argc", scalar .unsignedShort),
     ("argv", .flex (ptr "sqlite3_value *"))]
  | .str =>
    [("db", ptr "sqlite3 *"),
     ("zText", ptr "char *"),
     ("nAlloc", scalar .unsignedInt),
     ("mxAlloc", scalar .unsignedInt),
     ("nChar", scalar .unsignedInt),
     ("accError", scalar .unsignedChar),
     ("printfFlags", scalar .unsignedChar)]
  | .backup =>
    [("pDestDb", ptr "sqlite3 *"),
     ("zDestDb", ptr "char *"),
     ("pDest", ptr "Btree *"),
     ("iDestSchema", scalar .unsignedInt),
     ("bDestLocked", scalar .int),
     ("iNext", scalar .unsignedInt),
     ("pSrcDb", ptr "sqlite3 *"),
     ("pSrc", ptr "Btree *"),
     ("rc", scalar .int),
     ("nRemaining", scalar .unsignedInt),
     ("nPagecount", scalar .unsignedInt),
     ("isAttached", scalar .int),
     ("pNext", ptr "sqlite3_backup *")]
  | .funcDef =>
    [("nArg", scalar .short),
     ("funcFlags", scalar .unsignedInt),
     ("pUserData", ptr "void *"),
     ("pNext", ptr "FuncDef *"),
     ("xSFunc", callback "void (*)(sqlite3_context *, int, sqlite3_value **)"),
     ("xFinalize", callback "void (*)(sqlite3_context *)"),
     ("xValue", callback "void (*)(sqlite3_context *)"),
     ("xInverse", callback "void (*)(sqlite3_context *, int, sqlite3_value **)"),
     ("zName", ptr "const char *"),
     ("u", .embedded .funcLinks)]
  | .vdbeOp =>
    [("opcode", scalar .unsignedChar),
     ("p4type", scalar .signedChar),
     ("p5", scalar .unsignedShort),
     ("p1", scalar .int),
     ("p2", scalar .int),
     ("p3", scalar .int),
     ("p4", .embedded .p4)]
  | .walIndexHdr =>
    [("iVersion", scalar .unsignedInt),
     ("unused", scalar .unsignedInt),
     ("iChange", scalar .unsignedInt),
     ("isInit", scalar .unsignedChar),
     ("bigEndCksum", scalar .unsignedChar),
     ("szPage", scalar .unsignedShort),
     ("mxFrame", scalar .unsignedInt),
     ("nPage", scalar .unsignedInt),
     ("aFrameCksum", .array .unsignedInt 2),
     ("aSalt", .array .unsignedInt 2),
     ("aCksum", .array .unsignedInt 2)]
  | .cellInfo =>
    [("nKey", scalar .longLong),
     ("pPayload", ptr "u8 *"),
     ("nPayload", scalar .unsignedInt),
     ("nLocal", scalar .unsignedShort),
     ("nSize", scalar .unsignedShort)]
  | .hiddenIndexInfo =>
    [("pWC", ptr "WhereClause *"),
     ("pParse", ptr "Parse *"),
     ("eDistinct", scalar .int),
     ("mIn", scalar .unsignedInt),
     ("mHandleIn", scalar .unsignedInt),
     ("aRhs", .flex (ptr "sqlite3_value *"))]

end Silmaril.SqliteABI
